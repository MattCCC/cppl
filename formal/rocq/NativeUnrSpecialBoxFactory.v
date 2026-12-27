(* A factory passes an xvalue. Its parameter has already consumed
   the source when allocation is requested, even on a refusal. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelLogic NativeKernelBoxes NativeKernelBoxRequests NativeKernelOpenObjects
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLogic NativeUnrTableNames
  NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues
  NativeUnrSpecialStores NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialCopy
  NativeUnrSpecialContext NativeUnrSpecialBox
  NativeUnrSpecialAcceptanceStorage NativeUnrSpecialBoxAccess NativeUnrSpecialBoxSites.
From CppL Require NativeUnrTableLibrary NativeUnrRun NativeUnrRealize NativeUnrSource NativeUnrMachine.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module R := NativeUnrRun.
Module M := NativeUnrMachine.
Module Src := NativeUnrSource.
Module H := NativeUnrTableLibrary.
Lemma factory_outcome : forall E v M n p M',
  is_object v -> fetch M p = Some v -> root p <> n ->
  assign false M p (moved_from v) = Some M' ->
  ends (kernel E 10 [RMove p]) (State M n)
    match serve E (S (S n)) 0 [Object (object_type v)] with
    | Some e => Raised (State M' (S (S (S n)))) e
    | None => Returned (State M' (S (S (S n)))) (RVal (box v))
    end.
Proof.
  intros E v M n p M' Obj At Away Change.
  assert (O : one_object v = true) by (destruct v; first [contradiction|reflexivity]).
  pose proof (object_proper v O) as P.
  apply ends_of. enter.
  repeat lazymatch goal with
  | |- wp (NativeCxxMachine.into _ _ RAny (RMove p)) _ _ _ => fail
  | |- _ => step
  end.
  eapply wp_into_move; [rewrite fetch_there by exact Away; exact At| |].
  - destruct v; try contradiction; repeat split; discriminate.
  - assert (Scalar : is_scalar v = false) by (destruct v; first [contradiction|reflexivity]).
    rewrite Scalar. eexists. split; [eapply assign_there; [exact Away|exact Change]|].
    NativeKernelBoxRequests.walk O. rewrite type_here. apply wp_answered.
    destruct (serve E (S (S n)) 0 _) as [e|]; [NativeKernelBoxRequests.walk O; reflexivity|].
    NativeKernelBoxRequests.walk O. rewrite Scalar. NativeKernelBoxRequests.walk O. reflexivity.
Qed.

Definition after_call E n v N :=
  Some match serve E (S (S n)) 0 [Object (object_type v)] with
       | Some e => Raised (State N (S (S (S n)))) e
       | None => Returned (State N (S (S (S n)))) (RVal (box v))
       end.

Lemma entered : forall E v M n p M',
  is_object v -> fetch M p = Some v -> root p <> n ->
  assign false M p (moved_from v) = Some M' ->
  NativeUnrRealize.reaches E R.kernel_enter R.kernel_open
    (after_call E n v M') (Src.call 10 [RMove p]) (State M n).
Proof.
  intros E v M n p M' Obj At Away Change.
  destruct (factory_outcome (R.choosing_as E) v M n p M' Obj At Away Change) as [d Run].
  pose proof (Run d (Nat.le_refl d)) as End. rewrite R.answers_alike in End.
  pose proof (R.kernel_realized E d d 10 [RMove p] (State M n)) as Reach.
  change (kernel_at (R.choosing_as E) d 10 [RMove p] d (State M n))
    with (kernel (R.choosing_as E) 10 [RMove p] d (State M n)) in Reach.
  rewrite End in Reach. unfold after_call. destruct (serve E _ _ _); exact Reach.
Qed.

(* Both clocks refer to the same storage request. The source machine
   spends two names for the shell and parameter. The physical machine
   gives these objects private automatic names. *)
Definition factory E source s p M' h v w A points :=
  NativeUnrRealize.reaches E R.kernel_enter R.kernel_open (after_call E (next s) v M') source s /\
  twp E kernel_special (H.call false of_any 10%positive [HMove (Raw p)]) h
    (fun ns t x => exists u, leaves (Raw p) (left_by w) h u /\ blocks u = blocks h /\
      next (client u) = S (S (next s)) /\ settled_at t (Raw p) (left_by w) /\
      stands points (memory (blocks t)) (moved_from v) (left_by w) [] /\
      constructed_box points E u v A ns t x).

Theorem move_to_box : forall E s p M' h v w A points,
  is_object v -> movable v = true -> fetch (memory s) p = Some v -> root p <> next s ->
  assign false (memory s) p (moved_from v) = Some M' ->
  next (client h) = S (S (next s)) -> settled_at h (Raw p) w ->
  stands points (memory (blocks h)) v w A -> NoDup A -> numbered h ->
  factory E (Src.call 10 [RMove p]) s p M' h v w A points.
Proof.
  intros E [M n] p M' h v w A points Obj Mv At Away Put Clock S Rep D Nu.
  split; [exact (entered E v M n p M' Obj At Away Put)|].
  apply member_called; [reflexivity|].
  eapply twp_mono; [exact (box_forwarded points E h (HMove (Raw p)) v w A S Obj Rep Mv D Nu)|].
  intros ns t x (u & Left & Blocks & C & B).
  exists u. split; [exact Left|]. split; [exact Blocks|]. split; [exact (eq_trans C Clock)|].
  split.
  - destruct (leaves_settled _ _ _ _ _ S
      (left_fits _ (lies_takeable _ _ _ _ _ (stands_lies _ _ _ _ _ Rep) Mv)) Left) as [F Tail].
    split; [cbn [spot_fetch] in *; rewrite (proj1 (proj1 (proj2 B))); exact F|].
    exact Tail.
  - exact (conj (left_goal_holds _ _ _ _ _ Rep Mv _) B).
Qed.

Lemma open_movable_type : forall T, movable (enc_any_type T) = true.
Proof. intros []; reflexivity. Qed.
Lemma open_movable_term : forall t, movable (enc_any_term t) = true.
Proof.
  intros []; try reflexivity; unfold enc_any_term; cbn [enc_any_term_node movable snd forallb];
    rewrite open_movable_type; reflexivity.
Qed.
Lemma open_movable_prop : forall P, movable (enc_any_prop P) = true.
Proof.
  intros [T a b | T [B|] | [A|] [B|] | [A|] [B|] | [A|] [B|] | | T [B|] |]; try reflexivity;
    unfold enc_any_prop; cbn [enc_any_prop_node movable snd forallb box];
    rewrite ?open_movable_type, ?open_movable_term; reflexivity.
Qed.

Definition empty_frame := HStore (State [] 0) (State [] 0) (State [] 0) 0 0.
Lemma empty_numbered : numbered empty_frame.
Proof. split; [constructor|intros a c F; discriminate F]. Qed.

(* Any represented argument, even before the gap walk. In particular
   every Proposition argument of a parsed factory is such an argument. *)
Definition factory_argument v := is_object v /\ movable v = true /\ represents v (fun _ => True).
Theorem any_proposition : forall P, factory_argument (enc_any_prop P).
Proof.
  intro P. split; [exact I|]. split; [apply open_movable_prop|].
  intro h. destruct (represented_open_prop P h) as (n & t & w & E & _ & S).
  exists n,t,w. exact (conj E (conj I S)).
Qed.

Definition instance_at E source M n a g v :=
  exists h w A, numbered h /\ NoDup A /\ settled_at h (Raw (at_cell a)) w /\
    forall points, stands points (memory (blocks h)) v w A /\
      factory E source (State M n) (at_cell a)
        (update a (Cell g (moved_from v)) M) h v w A points.

Theorem construct_argument : forall E M n a g v,
  factory_argument v -> lookup a M = Some (Cell g v) -> a <> n ->
  instance_at E (Src.call 10 [RMove (at_cell a)]) M n a g v.
Proof.
  intros E M n a g v (Obj & Mv & Stored) At Away.
  destruct (Stored empty_frame) as (m & t & w & G & _ & L).
  set (h := HStore (State (update a (Cell g w) M) (S (S n))) (State [] 0) (blocks t) 0 0).
  assert (Nu : numbered h) by exact (numbered_enlarged _ _ _ G empty_numbered).
  assert (CellAt : settled_at h (Raw (at_cell a)) w).
  { apply raw_cell with (g := g). eapply lookup_update_same. exact At. }
  exists h,w,(seq 0 m). split; [exact Nu|]. split; [apply seq_NoDup|]. split; [exact CellAt|].
  intro points. pose proof (lies_stands _ _ _ _ _ (L points)) as Rep.
  split; [exact Rep|]. apply move_to_box; try assumption; try reflexivity.
  - exact (fetch_cell _ _ _ _ At).
  - exact (assign_cell _ _ _ _ _ At).
  - apply seq_NoDup.
Qed.

Theorem constructed_at_sites : forall i es, In (i,ECall (EFunction 10) es) parsed ->
  exists x, forall E sc env t M n a g v,
    assoc "std::move" env = None -> assoc x env = Some (M.LObj t (at_cell a)) ->
    factory_argument v -> lookup a M = Some (Cell g v) -> a <> n ->
    instance_at E (evaluated sc env (ECall (EFunction 10) es)) M n a g v.
Proof.
  intros i es Site. destruct (constructors _ _ Site) as (x & _ & Dispatch).
  exists x. intros E sc env t M n a g v Move At Good CellAt Away.
  rewrite (Dispatch _ _ _ _ Move At). exact (construct_argument _ _ _ _ _ _ Good CellAt Away).
Qed.

Theorem make_proposition : forall E s P,
  let v := enc_any_prop P in let p := at_cell (next s) in
  instance_at E (Src.call 10 [RMove p]) (memory (M.born v s)) (S (next s)) (next s) 0 v.
Proof.
  intros E s P v p. apply construct_argument; [apply any_proposition|apply lookup_cons_eq|lia].
Qed.
