(* The same implicit move in a by-value parameter and a return.
   Follow both machines up to the continuation, preserving the
   destructor on the stack, including the path for unwinding. *)
From Stdlib Require Import List String ZArith Arith.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeSourceOctets NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLibrary NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree
  NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues
  NativeUnrSpecialStores NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove
  NativeUnrSpecialEnd NativeUnrSpecialContext NativeUnrSpecialAcceptanceStorage
  NativeUnrSpecialAcceptance NativeUnrCapabilityMove NativeUnrOwnedPublication NativeUnrHost.
From CppL Require NativeUnrSpecialReturn NativeUnrTableSource NativeUnrMachine NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

Module B := NativeUnrTableSource.

(* The outer type of a stored object is the same on both machines.
   A Box may change representation anywhere inside the value. *)
Inductive value_shape : rty -> value -> value -> Prop :=
| ObjectShape c fs gs : c <> s_pair -> value_shape (RClass c) (VObj c fs) (VObj c gs)
| VectorShape t xs ys : value_shape (RVec t) (VVec t xs) (VVec t ys)
| OptionalShape t x y : value_shape (ROpt t) (VOpt t x) (VOpt t y)
| ExpectedShape t e b x y : value_shape (RExp t e) (VExp t e b x) (VExp t e b y)
| VariantShape ts i x y : value_shape (RVariant ts) (VAlt i x) (VAlt i y).

Lemma shape_cast : forall ty x w, value_shape ty x w ->
  coerce kernel_layout conversion_depth ty x = Some x /\
  coerce kernel_layout conversion_depth ty w = Some w.
Proof.
  intros ty x w Kind. destruct Kind; split; try reflexivity;
    first [cbn [coerce conversion_depth has_type]; now rewrite Pos.eqb_refl | now destruct b].
Qed.

Definition parameter s q x ty M :=
  (forall (D : Type) E d sc u name env (body : NativeCxxSemantics.environment -> exec D),
    resolved kernel_names sc u = Some ty -> is_reference u = false ->
    NativeCxxSemantics.declare kernel_names kernel_layout E sc u name (RMove q) env body d s =
    NativeCxxMachine.with_cell x (fun p => body ((name, NativeCxxSemantics.BObj ty p) :: env))
      d (State M (next s))) /\
  forall (D : Type) E enter open marks sc u name env (body : A.links -> L.prog D) k K,
    resolved kernel_names sc u = Some ty -> is_reference u = false ->
    let n := next s in
    A.comes E enter open
      (A.Running (NativeUnrSource.declare kernel_names kernel_layout marks sc u name (RMove q) env body k) K s)
      (A.Running (body ((name, A.LObj ty (at_cell n)) :: env) (fun a => A.Leave (k a)))
        (A.Automatic n :: K) (A.born x (State M n))).

Definition returns s q x ty M :=
  (forall E d, NativeCxxSemantics.finish kernel_layout E (ByValue ty) (RMove q) d s =
    Some (Returned (State M (next s)) (CReturn (RVal x)))) /\
  forall E enter open k K, A.comes E enter open
    (A.Running (NativeUnrSource.finish kernel_layout (ByValue ty) (RMove q) k) K s)
    (A.Running (k (CReturn (RVal x))) K (State M (next s))).

Lemma value_continuations : forall s q x w ty M,
  value_shape ty x w ->
  moved_at s q x M ->
  (forall E d, NativeCxxMachine.obtain E (RMove q) d s = Some (Returned (State M (next s)) x)) ->
  parameter s q x ty M /\ returns s q x ty M.
Proof.
  intros s q x w ty M Kind (_ & _ & _ & Run) Eval.
  pose proof (proj1 (shape_cast _ _ _ Kind)) as Cast.
  assert (Init : forall k, L.initialize kernel_layout ty x k = k x).
  { intros k. destruct Kind; cbn [L.initialize]; rewrite Cast; reflexivity. }
  assert (Into : forall E d, NativeCxxMachine.into E kernel_layout ty (RMove q) d s =
    Some (Returned (State M (next s)) x)).
  { intros E d. destruct Kind; unfold NativeCxxMachine.into, chain;
      rewrite Eval; cbn [NativeCxxMachine.initialize]; rewrite Cast; reflexivity. }
  split; [split|].
  - intros D E d sc u name env body Ty Val.
    unfold NativeCxxSemantics.declare. rewrite Ty, Val.
    destruct Kind; unfold chain; rewrite Into; reflexivity.
  - intros D E enter open marks sc u name env body k K Ty Val n.
    unfold NativeUnrSource.declare. rewrite Ty, Val.
    destruct Kind; unfold L.into, L.sequel;
      (eapply A.comes_trans; [apply Run|cbn beta; rewrite Init; eapply A.comes_one; reflexivity]).
  - split.
    + intros E d. unfold NativeCxxSemantics.finish, chain. now rewrite Into.
    + intros E enter open k K. unfold NativeUnrSource.finish.
      destruct Kind; unfold L.into, L.sequel;
        (eapply A.comes_trans; [apply Run|cbn beta; rewrite Init; apply A.Arrived; exact I]).
Qed.

Definition received x h l w empty points cells t :=
  leaves l empty h t /\ settled_at t l empty /\
  stands points (memory (blocks t)) (moved_from x) empty [] /\
  (aside l cells -> stands points (memory (blocks t)) x w cells) /\
  (numbered h -> numbered t /\
    (forall E k K, reach E kernel_special (TRunning (TDelete empty k) K t)
      (fun ns y => ns = [] /\ y = TRunning k K t)) /\
    (aside l cells -> forall E k K, reach E kernel_special (TRunning (TDelete w k) K t)
      (fun ns y => ns = [] /\ y = TRunning k K (without cells t)))).

Lemma received_from : forall x h l w empty points cells t, NoDup cells ->
  leaves l empty h t -> settled_at t l empty ->
  stands points (memory (blocks t)) (moved_from x) empty [] ->
  (aside l cells -> stands points (memory (blocks t)) x w cells) ->
  received x h l w empty points cells t.
Proof.
  intros x h l w empty points cells t Distinct Left At Empty Rep.
  split; [exact Left|]. split; [exact At|]. split; [exact Empty|]. split; [exact Rep|]. intro N.
  pose proof (leaves_numbered _ _ _ _ Left (proj2 (proj2 (proj2 At))) N) as Nt.
  split; [exact Nt|]. split.
  - intros F k K.
    eapply (end_goal_holds points F _ _ _ _ _ _ _ Empty (NoDup_nil _) Nt).
    apply reach_here. split; [reflexivity|now rewrite without_nil].
  - intros Apart F k K.
    eapply (end_goal_holds points F _ _ _ _ _ _ _ (Rep Apart) Distinct Nt).
    apply reach_here. split; reflexivity.
Qed.

Definition argument h l w ty (Q : hstore -> Prop) :=
  forall (D : Type) E batch T sc p env (body : B.benv -> tprog D) k K,
    htyped kernel_names [("T", i_key T)] sc (par_type p) = Some ty ->
    is_reference (par_type p) = false ->
    let call := NativeUnrSpecialSource.bind kernel_names kernel_written B.kernel_shape
      kernel_layout batch T sc p (HMove l) env body in
    reach E kernel_special (TRunning (call k) K h) (fun ns y =>
      ns = [] /\ exists t, Q t /\
        let n := next (autos t) in
        let last := z <- peek (top n) ; delete z in
        settled_at (pushed w t) (top n) w /\
        y = TRunning
          (body ((par_name p, B.BObj ty (top n)) :: env)
            (fun a => TLeave (last (fun _ => TLeave (k a)))))
          (TCleanup (last (fun _ => TResume)) :: TAutomatic n :: K) (pushed w t)).

Lemma bind_move : forall (D : Type) batch T sc p l env (body : B.benv -> tprog D) ty,
  htyped kernel_names [("T", i_key T)] sc (par_type p) = Some ty ->
  is_reference (par_type p) = false ->
  NativeUnrSpecialSource.bind kernel_names kernel_written B.kernel_shape kernel_layout batch T
    sc p (HMove l) env body =
    (z <- NativeUnrSpecialSource.into kernel_written B.kernel_shape kernel_layout batch ty (HMove l) ;
      scoped z (fun m => body ((par_name p, B.BObj (NativeCxxHeap.declared ty z) m) :: env))).
Proof.
  intros D batch T sc p l env body ty Ty Val. unfold NativeUnrSpecialSource.bind.
  destruct (par_type p); try discriminate Val; rewrite Ty; reflexivity.
Qed.

Lemma written_parameter : forall h l x w ty (Q : hstore -> Prop), value_shape ty x w ->
  (forall E batch, twp E kernel_special
    (NativeUnrSpecialSource.into kernel_written B.kernel_shape kernel_layout batch ty (HMove l))
    h (fun ns t y => ns = [] /\ y = Normal w /\ Q t)) ->
  argument h l w ty Q.
Proof.
  intros h l x w ty Q Kind Run D E batch T sc p env body k K Ty Val.
  assert (Decl : NativeCxxHeap.declared ty w = ty) by (destruct Kind; reflexivity).
  cbn zeta. rewrite (bind_move _ batch T sc p l env body ty Ty Val). unfold sequel. eapply reach_twp; [apply Run|].
  intros ns t y (-> & -> & Get). cbn [lands]. rewrite Decl. unfold scoped, with_auto, destroying.
  apply reach_begin. apply reach_enter. apply reach_here. split; [reflexivity|].
  exists t. split; [exact Get|]. split; [exact (settled_top _ 0 w 0 t eq_refl)|reflexivity].
Qed.

Definition by_value s q x h l w empty points cells ty :=
  (exists M, moved_at s q x M /\ parameter s q x ty M /\ returns s q x ty M) /\
  let Q := received x h l w empty points cells in
  (forall E batch, twp E kernel_special
    (NativeUnrSpecialSource.into kernel_written B.kernel_shape kernel_layout batch ty (HMove l))
    h (fun ns t y => ns = [] /\ y = Normal w /\ Q t)) /\
  argument h l w ty Q.

Lemma by_value_move : forall s q x h l w empty points cells ty,
  value_shape ty x w -> NoDup cells ->
  transports s q x h l w empty points cells -> by_value s q x h l w empty points cells ty.
Proof.
  intros s q x h l w empty points cells ty Kind Distinct (M & Move & Eval & Written).
  split.
  - exists M. exact (conj Move (value_continuations _ _ _ _ _ _ Kind Move Eval)).
  - cbn zeta. enough (Run : forall E batch, twp E kernel_special
      (NativeUnrSpecialSource.into kernel_written B.kernel_shape kernel_layout batch ty (HMove l))
      h (fun ns t y => ns = [] /\ y = Normal w /\ received x h l w empty points cells t)).
    { exact (conj Run (written_parameter _ _ _ _ _ _ Kind Run)). }
    intros E batch. unfold NativeUnrSpecialSource.into.
    eapply twp_sequel; [exact (Written E batch)|].
    intros ns t y (-> & -> & Left & At & _ & _ & _ & _ & Empty & Rep).
    rewrite (proj2 (shape_cast _ _ _ Kind)). apply twp_done.
    split; [reflexivity|]. split; [reflexivity|].
    exact (received_from _ _ _ _ _ _ _ _ Distinct Left At Empty Rep).
Qed.

(* The payload may be arbitrarily deep in a represented container.
   In particular a vector transfers the storage of all its elements. *)
Theorem stored_by_value : forall s q x h l w points cells ty,
  value_shape ty x w -> fetch (memory s) q = Some x -> settled_at h l w ->
  stands points (memory (blocks h)) x w cells -> movable x = true -> NoDup cells ->
  by_value s q x h l w (left_by w) points cells ty.
Proof.
  intros s q x h l w points cells ty Shape F S Rep M D.
  apply by_value_move; [exact Shape|exact D|].
  eapply transfer_at; [exact F| | | |exact S| |exact Rep|exact M];
    destruct Shape; try reflexivity; try (intros; discriminate).
  intros a b Eq. injection Eq as E _. contradiction.
Qed.

Theorem context_by_value : forall s q h l points ds r,
  let x := enc_context ds r in
  fetch (memory s) q = Some x -> settled_at h l x ->
  by_value s q x h l x (enc_context [] None) points [] (RClass C_Context).
Proof.
  intros s q h l points ds r x F Here.
  exact (stored_by_value s q x h l x points [] (RClass C_Context)
    (ObjectShape C_Context _ _ ltac:(discriminate)) F Here (inline_stands _ (inline_context ds r) points _) eq_refl (NoDup_nil _)).
Qed.

Definition result_type (wrapper : bool) :=
  if wrapper then RExp (RClass C_Acceptance) (RClass C_Rejection) else RClass C_Acceptance.

Definition takes_payload P r b p h n z :=
  forall wrapper s q u l points,
    let x := wrapped wrapper (payload P r b) in
    let w := wrapped wrapper (C.acceptance_object p r b) in
    let cells := seq (next (blocks h)) n in
    fetch (memory s) q = Some x -> settled_at u l w ->
    (forall i, In i cells -> lookup i (memory (blocks u)) = lookup i (memory (blocks z))) ->
    by_value s q x u l w (wrapped wrapper C.emptied) points cells (result_type wrapper).

(* A moved-from Acceptance participates as well. Invalidation does not
   require a separate rule or an assumption that the claim is valid. *)
Theorem acceptance_by_value : forall P h, exists n z p,
  enlarged n h z /\ (numbered h -> numbered z) /\
  forall r b, takes_payload P r b p h n z.
Proof.
  intros P h. destruct (acceptance_storage P h) as (n & z & p & G & N & _ & Rep).
  exists n, z, p. split; [exact G|]. split; [exact N|].
  intros r b wrapper s q u l points x w cells F S Same.
  replace (wrapped wrapper C.emptied) with (left_by w) by (destruct wrapper; reflexivity).
  apply stored_by_value; [destruct wrapper; constructor; discriminate|exact F|exact S| |apply movable_payload|apply seq_NoDup].
  apply lies_stands. eapply lies_frame; [exact Same|].
  exact (stands_lies _ _ _ _ _ (Rep points r b wrapper)).
Qed.

Definition published_moves c result v t :=
  forall a D op j, let h := HStore t a D op j in numbered h ->
  exists P n z p, let r := revision c in
    result = RVal (wrapped true (payload P r true)) /\
    C.claim (payload P r true) = Some (v,r) /\
    enlarged n h z /\ numbered z /\ NativeUnrSpecialReturn.conversion (machine c) h n z P p r true /\
    takes_payload P r true p h n z.

Theorem owned_moves : forall c result v t, owned c result v t -> published_moves c result v t.
Proof.
  intros c result v t Owned a D op j h N.
  destruct (Owned a D op j N) as (P & n & z & p & Eq & Claim & G & Nz & Cv & [Kept _] & _).
  exists P, n, z, p. split; [exact Eq|]. split; [exact Claim|].
  split; [exact G|]. split; [exact Nz|]. split; [exact Cv|].
  intros wrapper s q u l points x w cells F S Same.
  apply by_value_move; [destruct wrapper; constructor; discriminate|apply seq_NoDup|exact (Kept wrapper s q u l points F S Same)].
Qed.

Corollary published_by_value : forall c im s es u t result v,
  start source_host source_octets entry_point s ->
  observe_arguments source_host s = Some (Check c im) ->
  NativeUnrTarget.path source_host s es u ->
  observe_exit source_host u = Some (Returned t result) -> verdict_of result = Publishes v ->
  publication c result v /\ published_moves c result v t.
Proof.
  intros c im s es u t result v St Args Path Exit Verdict.
  destruct (source_result_owned _ _ _ _ _ _ _ _ St Args Path Exit Verdict) as [Pub Own].
  exact (conj Pub (owned_moves _ _ _ _ Own)).
Qed.
