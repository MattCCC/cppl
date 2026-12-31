(* Resume the quotient callback at the checked source tail of
   Builder::define_division and build the temporary remainder. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearFactors
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTableRangeSteps NativeUnrTablePathSingleton
  NativeUnrTablePathReturn NativeUnrTablePathRank.
From CppL Require Import NativeUnrTablePathGuard NativeUnrTablePathWrapPush
  NativeUnrTablePathConvertText NativeUnrTablePathConverted.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).

Definition check_quotient :=
  SIf false SSkip (CExpr (EUn UNot (EId "quotient" [])))
    (SBlock (SReturn (Some (ECall (EId "std::unexpected" [])
      [ECall (EMember (EId "quotient" []) "error") []])))) SSkip.
Definition remainder_call :=
  ECall (EMethod EThis true C_Builder 443)
    [EId "type" []; EList [ECall (EFunction 235)
      [EId "PrimOp::Remainder" []; EId "type" []; EMember (EId "primitive" []) "arguments"]]].
Definition remainder_prefix tail :=
  SSeq check_quotient (SSeq (SDecl TyAuto "rest" (IEq remainder_call)) tail).
Definition quotient_address n := quotient_cell (S (S n)).
Definition checked_callback a p n tail :=
  quotient_continuation a p (at_cell (S n)) (RClass 9%positive)
    (at_cell (quotient_address n)) (remainder_prefix tail) (exit_scope n).

Definition remainder_site tail :=
  kernel_function 449 = Some (division_method
    (guard_stmt (SBlock (SReturnList [])) SSkip (SSeq variable_declaration (remainder_prefix tail)))).

Lemma checked_site : forall a p n ret,
  quotient_callback a p n ret ->
  exists tail, remainder_site tail /\ ret = checked_callback a p n tail.
Proof.
  intros * (rest & Source & ->).
  assert (At : exists tail, remainder_site tail).
  { unfold remainder_site.
    let decl := eval vm_compute in (kernel_function 449) in
    change (exists tail, decl = Some (division_method
      (guard_stmt (SBlock (SReturnList [])) SSkip (SSeq variable_declaration (remainder_prefix tail))))).
    eexists. reflexivity. }
  destruct At as [tail At]. exists tail. split; [exact At|].
  unfold remainder_site in At. rewrite At in Source. injection Source as <-. reflexivity.
Qed.

Definition index_box yes v := VExp (RInt (KU 32)) (RClass C_CoreError) yes v.
Definition quotient_result ok v := RVal (index_box ok v).
Definition quotient_env a p n d :=
  ("quotient",LObj (RExp (RInt (KU 32)) (RClass C_CoreError)) (at_cell d)) ::
  division_names a p (at_cell (S n)) (NativeCxxValue.member p F_type)
    (at_cell (quotient_address n)) (RClass 9%positive).
Definition remainder_callback a p n d tail (r : rv) :=
  let env := quotient_env a p n d in
  let t := declared_type kernel_names kernel_global kernel_tables division_scope
    (NativeUnrSource.declared env) RAny (IEq remainder_call) in
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables NativeUnrRun.kernel_marks None RAny v
      (fun slot => run_statement division_kind None (("rest",LObj t slot)::env) tail (fun _ => done CNext))
      (fun c => Leave (Leave (exit_scope n c)))).

Definition remainder_term w s x y := Syntax.Prim Syntax.ORem w s [x;y].
Definition remainder_vector w s x y := Factory.arg_value [remainder_term w s x y].
Definition remainder_arguments a p w s x y :=
  [RLoc (at_cell a); RLoc (NativeCxxValue.member p F_type); RVal (remainder_vector w s x y)].
Definition quotient_store (N : NativeCxxLogic.heap) d v := (d,Cell 0 (index_box true v)) :: N.
Definition quotient_code a p n tail d :=
  run_statement division_kind None (quotient_env a p n d) (remainder_prefix tail)
    (fun _ => done CNext) (fun u => Leave (Leave (exit_scope n u))).

Lemma quotient_begin : forall E a p n tail K M d v,
  passage E [] (Running (checked_callback a p n tail (quotient_result true v)) K (State M d))
    (Running (quotient_code a p n tail d) (Automatic d :: K) (State (quotient_store M d v) (S d))).
Proof. intros. expose_source. apply pass_begin. apply resting. Qed.

Definition remainder_order d := S (S (S d)).

Lemma remainder_factory : forall i a p n tail d M K v w s x y cls op,
  let ty := NativeCxxValue.member p F_type in let args := NativeCxxValue.member p F_arguments in
  let H := quotient_store M d v in let J := Automatic d :: K in let c := remainder_order d in
  let call := Invoke 443 (remainder_arguments a p w s x y) (remainder_callback a p n d tail) in
  let t := Factory.return_slot (S c) in
  fetch H p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  fetch H (at_cell a) = Some (VObj C_Builder cls) ->
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y -> Syntax.int_ty_ok w s = true ->
  exists k,
    let invoke := Invoke 235 (Factory.primitive_args Syntax.ORem w s [x;y]) k in
    passage (actual i) [(c,0,vector_copy x y)]
      (Running (quotient_code a p n tail d) J (State H (S d)))
      (ends (fun _ => invoke) J (State H (S c)) (granted i c (vector_copy x y))) /\
    passage (actual i) [(t,0,copy_needs (remainder_vector w s x y))]
      (Running (k (RVal (enc_of_term (remainder_term w s x y)))) J (State H t))
      (ends (fun _ => call) J (State H (S t)) (granted i t (copy_needs (remainder_vector w s x y)))).
Proof.
  intros i a p n tail d M K v w s x y cls op ty args H J c call t Prim Builder X Y Valid.
  destruct (primitive_parts _ _ _ _ _ _ _ Prim) as (Target & Vector).
  assert (Inside : NativeCxxValue.path (NativeCxxValue.member p F_arguments) <> []).
  { cbn [NativeCxxValue.path NativeCxxValue.member]. destruct (NativeCxxValue.path p); discriminate. }
  assert (OK : copying (arguments_value x y) = CopyOk)
    by exact (NativeKernelTrees.trees_copy [x;y] (conj X (conj Y I))).
  eexists. cbv zeta. split.
  - expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    expose_source. apply pass_order; intro first. cbv beta. binary_arguments.
    expose_source. apply pass_order; intro digit. cbv beta. factory_permutation digit.
    all: issue_factory Vector Target OK Inside.
  - assert (Term : NativeKernelTrees.term_fits (remainder_term w s x y)).
    { cbn [remainder_term NativeKernelTrees.term_fits every List.length].
      split; [exact (NativeKernelLinearValues.int_ty_ok_width _ _ Valid)|].
      split; [vm_compute; reflexivity|exact (conj X (conj Y I))]. }
    expose_source. rewrite NativeKernelValues.copying_vector.
    cbn [NativeKernelValues.copying_all].
    rewrite (NativeKernelTrees.tree_copies _ Term). apply pass_acquire.
    cbn [tick next]. unfold granted. destruct (serve _ _ _ _); [apply resting|].
    expose_source. eapply pass_peek; [exact Builder|reflexivity|apply resting].
Qed.

Definition division_heap a H n w s x y :=
  quotient_in (frame_heap a H n) (S (S n)) w s x y.
Definition quotient_stack n k K := Automatic (quotient_address n) :: division_stack n k K.
Definition finish_quotient n v := Leave (exit_scope n (CReturn v)).

(* std::unexpected takes a copy of the message, which can fail. The
   expected local has gone out of scope before quotient_term. *)
Lemma quotient_rejected : forall E a p n tail d M K err,
  core_error err ->
  passage E (rejection_cost d err)
    (Running (checked_callback a p n tail (quotient_result false err)) K (State M d))
    (ends (finish_quotient n) K (State M (rejection_clock d err)) (rejected_type E d err)).
Proof.
  intros * (kind & msg & _ & ->).
  expose_source. apply pass_begin. cbn [born memory next].
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  assert (Plain : NativeUnrMarks.declared_class marks division_scope "quotient" = None)
    by (subst; vm_compute; reflexivity).
  assert (Outside : NativeUnrMarks.table_here marks division_scope (EId "quotient" []) = false)
    by (subst; vm_compute; reflexivity).
  expose_source.
  lazymatch goal with |- context [NativeUnrSource.object_class ?m ?sc ?env ?e] =>
    change (NativeUnrSource.object_class m sc env e)
      with (NativeUnrMarks.declared_class m sc "quotient")
  end.
  rewrite Plain. expose_source. rewrite Outside. subst marks.
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source. eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|].
  expose_source. eapply pass_load;
    [exact (NativeCxxLogic.fetch_here_at _ _ _ [PError] _)|reflexivity|reflexivity|].
  destruct msg.
  { expose_source. apply pass_leave. apply resting. }
  unfold rejection_cost, rejected_type, rejection_clock. cbn [owns_storage orb].
  expose_source. apply pass_acquire. cbn [tick next memory].
  destruct (serve E _ _ _).
  - apply pass_drop. apply resting.
  - expose_source. apply pass_leave. apply resting.
Qed.

Lemma finish_division_at : forall E a H n q cell r d k K result L,
  let N := (q,cell) :: memory (frame_at a H n true) in
  a < n -> NativeKernelLinear.level_at H a r ->
  assign false H (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some L ->
  passage E [] (ends (finish_quotient n) (Automatic q :: division_stack n k K) (State N d) result)
    (ends k K (State L d) result).
Proof.
  intros * Low Base Put. destruct result; cbn [ends]; unfold N.
  - expose_source. apply pass_leave. unfold division_stack.
    expose_source. step_control. step_control. unfold close_scope.
    refine (passage_join E [] _ _ [] _ (release_fuel E a H n L r d _ _ Low Base Put) _).
    step_control. unfold frame_at. cbn [born memory next]. apply pass_leave.
    expose_source. step_control. apply resting.
  - apply pass_drop. exact (release_raised E a H n L r d k K _ Low Base Put).
Qed.

Lemma finish_division : forall E a H n w s x y r d k K result,
  let N := division_heap a H n w s x y in
  a < n -> NativeKernelLinear.level_at N a r -> (Z.of_nat (S r) < 4294967296)%Z ->
  exists L, NativeKernelLinear.level_at L a (S r) /\
    passage E [] (ends (finish_quotient n) (quotient_stack n k K) (State N d) result)
      (ends k K (State L d) result).
Proof.
  intros * Low Level Small.
  assert (Base : NativeKernelLinear.level_at H a r).
  { unfold NativeKernelLinear.level_at,N,division_heap,quotient_in,frame_at in Level.
    cbn [born memory next] in Level.
    rewrite !NativeCxxLogic.fetch_there in Level by (cbn [root]; unfold quotient_cell,arg_cell; lia).
    exact Level. }
  destruct (level_raise _ _ _ Base) as (L & Put). exists L. split.
  { rewrite (fuel_restored _ Small) in Put.
    exact (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put)). }
  exact (finish_division_at E a H n (quotient_address n) (Cell 0 (quotient_value w s x y))
    r d k K result L Low Base Put).
Qed.
