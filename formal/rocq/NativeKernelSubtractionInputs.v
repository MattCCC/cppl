(* Input validation for comparing a captured call with its heap
   projection. Here the arguments are whole expressions. Subobject
   reads remain supported by scan_operands for captured execution. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxLogic NativeCxxPlatform
  NativeKernelObjects NativeKernelLinearState NativeKernelCallerLifetime
  NativeKernelImageStorage NativeKernelImageNodes NativeKernelExpressionRead
  NativeKernelExpressionOwners NativeKernelExpressionScan NativeKernelTablePairRead.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Fixpoint live_check n (V : heap) :=
  match V with
  | [] => true
  | (a,_) :: tail => (a <? n) && live_check a tail
  end.

Lemma live_check_exact : forall V n, live_check n V = true <-> live (State V n).
Proof.
  induction V as [|[a c] V IH]; intros n; unfold live in *; cbn [live_check memory next stacked].
  - tauto.
  - now rewrite andb_true_iff, Nat.ltb_lt, IH.
Qed.

Definition whole r :=
  match r with RVal _ | RLoc (Place _ _ []) => true | _ => false end.

Lemma whole_contents : forall M r v x, whole r = true ->
  inspect_root M r = Some (v,x) -> v = x.
Proof.
  intros M [w|p|p] v x All Read.
  - now injection Read as <- <-.
  - destruct (root_contents _ _ _ _ Read) as (c & _ & _ & _ & Field).
    destruct p as [a g [|st tail]]; [now injection Field|discriminate].
  - discriminate.
Qed.

Definition before_donor lhs rhs R x :=
  if common_root lhs rhs then [] else [enc_expression R x].

Lemma scanned_roots : forall E low under im V lhs rhs R x D y,
  whole lhs = true -> whole rhs = true ->
  scan_operands E low under im V lhs rhs = Some ((R,x),(D,y)) ->
  let owners := before_donor lhs rhs R x ++ [enc_expression D y] in
  read_image E low under owners im = true /\ In (enc_expression R x) owners.
Proof.
  intros E low under im V lhs rhs R x D y A B Scan owners.
  apply scan_operands_exact in Scan as (_ & _ & v & w & L & H & Image).
  pose proof (whole_contents _ _ _ _ A L). pose proof (whole_contents _ _ _ _ B H).
  subst v w.
  unfold owners, before_donor, operand_owners in *.
  destruct (common_root lhs rhs) eqn:Shared.
  - rewrite (root_equality _ _ _ _ _ _ _ L H Shared) in Image |- *.
    split; [exact Image|now left].
  - split; [exact Image|now left].
Qed.

Definition check_inputs E low under im V m lhs rhs M n a b :=
  if live_check m V && whole lhs && whole rhs then
    match scan_operands E low under im V lhs rhs with
    | Some ((R,x),(D,y)) =>
      if forallb (accommodates E) (donor_blocks (before_donor lhs rhs R x) im D) then
        option_map (fun trees => ((R,x),(D,y),trees))
          (read_pair (common_root lhs rhs) M n a b R D)
      else None
    | None => None
    end
  else None.

Theorem check_inputs_exact : forall E low under im V m lhs rhs M n a b R x D y t u,
  check_inputs E low under im V m lhs rhs M n a b = Some ((R,x),(D,y),(t,u)) <->
  live (State V m) /\ whole lhs = true /\ whole rhs = true /\
  scan_operands E low under im V lhs rhs = Some ((R,x),(D,y)) /\
  forallb (accommodates E) (donor_blocks (before_donor lhs rhs R x) im D) = true /\
  pair_observation (common_root lhs rhs) M n a b R D t u.
Proof.
  intros E low under im V m lhs rhs M n a b R x D y t u. unfold check_inputs. split.
  - destruct (_ && _)%bool eqn:Direct; [|discriminate].
    destruct (scan_operands _ _ _ _ _ _ _) as [[[L i] [H j]]|] eqn:Scan; [|discriminate].
    destruct (forallb _ _) eqn:Space; [|discriminate].
    destruct (read_pair _ _ _ _ _ _ _) as [[l r]|] eqn:Trees; [|discriminate].
    intros Check. injection Check as -> -> -> -> -> ->.
    rewrite !andb_true_iff, live_check_exact in Direct. destruct Direct as [[Live A] B].
    split; [exact Live|]. split; [exact A|]. split; [exact B|].
    split; [reflexivity|]. split; [exact Space|].
    destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan)
      as [[_ [Fit [I _]]] [[_ [Good [J _]]] _]].
    exact (proj1 (read_pair_exact _ _ _ _ _ _ _ _ _ Fit I Good J) Trees).
  - intros (Live & A & B & Scan & Space & Pair).
    destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan)
      as [[_ [Fit [I _]]] [[_ [Good [J _]]] _]].
    rewrite (proj2 (live_check_exact _ _) Live), A, B, Scan, Space,
      (proj2 (read_pair_exact _ _ _ _ _ _ _ _ _ Fit I Good J) Pair).
    reflexivity.
Qed.

Example subobject_is_not_whole : forall a g st rest,
  whole (RLoc (Place a g (st::rest))) = false.
Proof. reflexivity. Qed.

Example repeated_cell_refused : forall m a c d tail,
  live_check m ((a,c)::(a,d)::tail) = false.
Proof. intros. cbn [live_check]. now rewrite Nat.ltb_irrefl, andb_false_r. Qed.
