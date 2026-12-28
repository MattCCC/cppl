(* Execution of normalize_primitive in kernel/src/arithmetic.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelFactSteps NativeKernelReader NativeKernelWork NativeKernelReading NativeKernelRendering
  NativeKernelTreeCopies NativeKernelPrimitiveResults NativeKernelContext.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* A reference to CoreLimits cannot point inside the vector being moved. *)
Definition no_limits (v : value) : Prop := forall path L, path_get path v <> Some (enc_limits L).

Lemma no_limits_fields : forall fs, Forall (fun kv => no_limits (snd kv)) fs ->
  forall f v, field_get f fs = Some v -> no_limits v.
Proof.
  intros fs F. induction F as [|[k x] fs X F IH]; intros f v H; [discriminate|].
  cbn [field_get] in H. destruct (Pos.eqb f k); [injection H as <-; exact X | exact (IH _ _ H)].
Qed.
Lemma no_limits_object : forall c fs, c <> C_CoreLimits ->
  Forall (fun kv => no_limits (snd kv)) fs -> no_limits (VObj c fs).
Proof.
  intros c fs N F [|[f| | | | | | |] p] L; try discriminate.
  - unfold enc_limits. cbn [path_get]. congruence.
  - cbn [path_get step_get]. destruct (field_get f fs) as [v|] eqn:H; [exact (no_limits_fields fs F f v H p L)|discriminate].
Qed.
Lemma no_limits_vector : forall A (enc : A -> value) t xs,
  Forall (fun x => no_limits (enc x)) xs -> no_limits (VVec t (map enc xs)).
Proof.
  intros A enc t xs F [|[| |i| | | | |] p] L; try discriminate.
  cbn [path_get step_get]. rewrite nth_error_map. destruct (nth_error xs i) as [x|] eqn:E; [|discriminate].
  rewrite Forall_forall in F. exact (F x (nth_error_In _ _ E) p L).
Qed.
Lemma no_limits_alt : forall i x, no_limits x -> no_limits (VAlt i x).
Proof.
  intros i x X [|[|j| | | | | |] p] L; try discriminate.
  cbn [path_get step_get]. destruct (Nat.eqb j i); [apply X|discriminate].
Qed.
Lemma no_limits_box : forall v, no_limits v -> no_limits (VUniq (Some v)).
Proof. intros v H [|[] p] L; try discriminate. exact (H p L). Qed.

Lemma no_limits_list : forall t xs, Forall no_limits xs -> no_limits (VVec t xs).
Proof.
  intros t xs F [|[| |i| | | | |] p] L; try discriminate.
  cbn [path_get step_get]. destruct (nth_error xs i) as [x|] eqn:E; [|discriminate].
  rewrite Forall_forall in F. exact (F x (nth_error_In _ _ E) p L).
Qed.

Ltac exclude_limits extra :=
  repeat first [assumption | extra | apply no_limits_alt | apply no_limits_box | apply no_limits_vector | apply no_limits_list
               | apply no_limits_object; [discriminate |] | progress cbn [snd]
               | progress unfold enc_int | progress unfold box
               | apply Forall_cons | apply Forall_nil
               | solve [intros [|[] p] L; discriminate] ].

Lemma no_limits_type : forall T, no_limits (enc_ty T).
Proof.
  induction T using ty_ind'; rewrite ?enc_ty_value, ?enc_ty_indexed, ?enc_ty_int, ?enc_ty_float; exclude_limits ltac:(fail).
Qed.
Lemma no_limits_term : forall t, no_limits (enc_of_term t).
Proof.
  induction t using term_ind';
    rewrite ?enc_term_call, ?enc_term_prim, ?enc_term_proj, ?enc_term_elem, ?enc_term_fprim, ?enc_term_lit, ?enc_term_var, ?enc_term_flit;
    exclude_limits ltac:(apply no_limits_type).
Qed.

Lemma separate_limits : forall p M g v r L,
  lookup p M = Some (Cell g v) -> no_limits v -> fetch M r = Some (enc_limits L) -> root r <> p.
Proof.
  intros p M g v r L H N F E. unfold fetch in F. rewrite E, H in F.
  destruct (current r (Cell g v)); [exact (N (path r) L F) | discriminate].
Qed.

Definition primitive_case (o : op) (w : nat) (s : bool) (ts : list term) : Prop := forall refuse a b d L steps g p q N n,
  below n N -> gives N a (VEnum E_PrimOp (Z.of_nat (op_number o))) -> gives N b (enc_int w (sign_number s)) -> limits_at N d L ->
  fits_width w -> fits_size (List.length ts) -> every term_fits ts ->
  p <> q -> lookup p N = Some (Cell g (VVec (RClass C_Term) (map enc_of_term ts))) ->
  lookup q N = Some (Cell 0 (VInt (KU 64) steps)) -> fits_word steps ->
  let after t := exists steps' g', fits_word steps' /\ (n <= next t)%nat /\
    memory t = update q (Cell 0 (VInt (KU 64) steps')) (update p (Cell g' (VVec (RClass C_Term) [])) N) in
  wp (kernel refuse (arithmetic_function "normalize_primitive" 0) [a; b; RMove (at_cell p); d; RLoc (at_cell q)])
    (fun t r => after t /\ expects (RClass C_Term) enc_of_term (fun u => term_fits u /\ u = nprim o w s ts) r)
    (fun t e => after t /\ only_allocation e) (State N n).

Ltac primitive_start :=
  intros refuse a b d L z g p q N n B A1 A2 [Lf D] W Len F Ne P Q Z after; subst after;
  pose proof (B _ _ P) as Pn; pose proof (B _ _ Q) as Qn;
  destruct d as [vl|r|r]; cbn [gives] in D; [subst vl | pose proof (fetch_root _ _ _ _ D B) as Rn;
    pose proof (separate_limits _ _ _ _ _ _ P (ltac:(apply no_limits_vector; apply Forall_forall; intros; apply no_limits_term)) D) as Rp;
    pose proof (separate_limits _ _ _ _ _ _ Q (ltac:(intros [|[] path] limits; discriminate)) D) as Rq | contradiction];
  cbn [every List.length map] in F, Len, P |- *;
  numerals; enter; inline_terms.

Lemma op_arity : forall o, primitive_arity (op_number o) = arity o.
Proof. intros. unfold primitive_arity. rewrite op_of_number. reflexivity. Qed.

Ltac primitive_step := first
  [ lazymatch goal with |- wp (obtain _ ?rv0) _ _ _ => is_var rv0;
      eapply wp_obtain_plain; [gives_here | cbn [memory]; extends_tac | reflexivity | copying_tac | reflexivity | cbv beta iota] end
  | lazymatch goal with
    | |- context [primitive_arity (op_number _)] => rewrite op_arity
    | |- context [supported_int _ (sign_number _)] => rewrite supported_signed
    | |- context [List.length (map _ _)] => rewrite length_map
    end
  | match goal with H : int_ty_ok ?w ?s = _ |- context [int_ty_ok ?w ?s] => progress rewrite H end
  | lazymatch goal with |- (_ <= Z.of_nat _ <= _)%Z => cbn [List.length arity]; lia end
  | advance_generation | fact_extra | own_step].
Ltac primitive_run := repeat (repeat primitive_step; try (split_if; try (exfalso; cbn [List.length arity Z.to_nat] in *; first [congruence|lia]))).

(* The arguments read distinct cells or move distinct vector elements.
   Check every order and use the same post-move store for the callee. *)
Ltac primitive_parameters :=
  let j := fresh "after_args" in let L := fresh "Later" in
  eapply wp_argument_result;
  [ evaluate_units; primitive_run; try solve [cbn [memory next]; split; [reflexivity | split; [reflexivity | lia]]]
  | intros j L; cbv beta iota ].

Ltac primitive_after :=
  match goal with H : lookup ?q ?N = Some (Cell 0 (VInt (KU 64) ?z)) |- _ =>
    split; [exists z; eexists; split; [assumption|]; split; [cbn [next]; lia|cbn [memory];
      rewrite update_commutes by lia; rewrite (update_self _ _ _ H); reflexivity]|]
  end.
Ltac primitive_raise :=
  lazymatch goal with |- _ /\ only_allocation _ => primitive_after; assumption end.

Lemma wrong_arity : forall o w s ts, List.length ts <> arity o -> primitive_case o w s ts.
Proof.
  intros o w s ts H. assert (Ar : arity o <= 3) by (destruct o; cbn; lia). pose proof (byte_op o) as Fo. primitive_start.
  all: primitive_run; try solve [primitive_raise].
  all: primitive_parameters; primitive_run; try solve [primitive_raise].
  all: primitive_after; left; exists (Prim o w s ts); split; [rewrite enc_term_prim; reflexivity|];
    split; [split; [exact W|split; assumption]|]; unfold nprim; rewrite (proj2 (Nat.eqb_neq _ _) H), orb_true_r; reflexivity.
Qed.

Lemma unsupported : forall o w s ts, int_ty_ok w s = false -> primitive_case o w s ts.
Proof.
  intros o w s ts Ok. assert (Ar : arity o <= 3) by (destruct o; cbn; lia). pose proof (byte_op o) as Fo. primitive_start.
  all: primitive_run; try solve [primitive_raise].
  all: primitive_parameters; primitive_run; try solve [primitive_raise].
  all: primitive_after; left; exists (Prim o w s ts); split; [rewrite enc_term_prim; reflexivity|];
    split; [split; [exact W|split; assumption]|]; unfold nprim; rewrite Ok; reflexivity.
Qed.
