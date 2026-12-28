From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeCxxFrames Linear Normalize NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit.
From CppL Require Import NativeUnrTableBuildPrefixFlow NativeUnrTableCache.
From CppL Require NativeUnrTablePathConvertScope NativeUnrTablePathValue NativeKernelPolynomial NativeKernelLinearValue NativeKernelLinearSteps.
From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableBuildWrapTail NativeUnrTableBuildWrapRange.
From CppL Require Import NativeUnrTableBuildWrapProduct NativeUnrTableScaleMultiply NativeUnrTableBuildWrapSums.
From CppL Require Import NativeUnrTableBuildBounded NativeUnrTableBuildWrapTools NativeUnrTableDepth.
From CppL Require NativeUnrTablePathMove NativeUnrTableIndexGuard.
From CppL Require Import NativeUnrTableBuildRead NativeUnrTableStaticTypes.
From CppL Require NativeKernelLinearValueModel.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathState.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTablePathConvertText NativeUnrTableSubtractLoop.
From CppL Require NativeUnrTablePathFind.
From CppL Require Import NativeUnrTableBuildMonomials NativeUnrTableBuildFactor.
Module P := NativeUnrTablePathValue.
From CppL Require NativeKernelLogic NativeKernelRing Semantics.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation pushed_frame := NativeKernelLinearRanges.scope_object.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Abbreviation sleeping a M n := (memory (frame_at a M n false)).


Definition after_factor (ret : control -> command) (_ : rv) := Leave (ret CNext).
Lemma single_write : forall E M n a term ty f key d K w s poly g rs b ix ret,
  let N := expression_cells M d w s poly g rs 0 in let L := factor_cells M d w s poly g rs b ix in
  let env := prepared_env a term ty n f key in
  let k := P.front_resume (expression_names env d) subtract_kind None first_tail ret in
  fits_index ix ->
  passage E [] (Running (k (NativeUnrTablePathFind.as_index ix)) K (State N b))
    (Running (factor_write d b [RVal (V_wide 1)] (after_factor ret)) (Automatic b::K) (State L (S (S b)))).
Proof.
  intros * Index.
  assert (Mark : NativeUnrMarks.table_here kernel_marks division_scope
       (EMember (EId "expression" []) "terms") = true) by (vm_compute; reflexivity).
  unfold NativeUnrTablePathFind.as_index. rewrite (NativeKernelLinearMembers.convert_index _ Index).
  expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_order; intro digit; cbv beta; rewrite Mark.
  eapply NativeUnrTablePathConvertScope.arguments_in_order
    with (rs:=[RLoc (payload b);RVal (V_wide 1)]).
  constructor.
  - intro h. expose_source.
    do 2 (eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
    eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|apply resting].
  - constructor; [intro h; apply resting |constructor].
Qed.

Lemma exact_write : forall E M n a term ty f key d K w s poly g rs b ix ret j ps,
  let N := expression_cells M d w s poly g rs 0 in let L := factor_cells M d w s poly g rs b ix in
  let env := prepared_env a term ty n f key in
  let k := P.loop_resume (expression_names env d) subtract_kind None exact_step (P.item_at d 0 j) ps ret in
  fits_index ix ->
  passage E [] (Running (k (NativeUnrTablePathFind.as_index ix)) K (State N b))
    (Running (factor_write d b [RLoc (NativeCxxValue.member (P.item_at d 0 j) NativeKernelLinear.F_coefficient)]
      (after_factor (P.loop_return (expression_names env d) subtract_kind None exact_step ps ret))) (Automatic b::K) (State L (S (S b)))).
Proof.
  intros * Index.
  assert (Mark : NativeUnrMarks.table_here kernel_marks division_scope
       (EMember (EId "expression" []) "terms") = true) by (vm_compute; reflexivity).
  unfold NativeUnrTablePathFind.as_index. rewrite (NativeKernelLinearMembers.convert_index _ Index).
  expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_order; intro digit; cbv beta; rewrite Mark.
  eapply NativeUnrTablePathConvertScope.arguments_in_order
    with (rs:=[RLoc (payload b);RLoc (NativeCxxValue.member (P.item_at d 0 j) NativeKernelLinear.F_coefficient)]).
  constructor.
  - intro h. expose_source.
    do 2 (eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
    eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|apply resting].
  - constructor; [intro h; apply resting |constructor].
Qed.

Lemma bounded_write : forall E M n a term ty f key d K w s poly g rs b ix ret j ps cf fs,
  let N := expression_cells M d w s poly g rs 0 in let L := factor_cells M d w s poly g rs b ix in
  let env := prepared_env a term ty n f key in
  let k := P.loop_resume (expression_names env d) subtract_kind None finite_step (P.item_at d 0 j) ps ret in
  S d < b -> nth_error (fst poly) j = Some (fs,cf) -> fits_wide cf -> fits_index ix ->
  exists choose, passage E [] (Running (k (NativeUnrTablePathFind.as_index ix)) K (State N b))
    (Running (Choose choose) (Automatic b::K) (State L (S b))) /\
  forall digit, exists next_call,
    passage E [] (Running (choose digit) (Automatic b::K) (State L (S (S b))))
      (Running (Invoke 432 (centered_args ty cf) next_call) (Automatic b::K) (State L (S (S (S b))))) /\
    forall v h, passage E [] (Running (next_call (RVal v)) (Automatic b::K) (State L h))
      (Running (factor_write d b [RVal v]
       (after_factor (P.loop_return (expression_names env d) subtract_kind None finite_step ps ret)))
        (Automatic b::K) (State L h)).
Proof.
  intros * Fresh At Wide Index.
  eexists. split.
  - assert (Mark : NativeUnrMarks.table_here kernel_marks division_scope
       (EMember (EId "expression" []) "terms") = true) by (vm_compute; reflexivity).
    unfold NativeUnrTablePathFind.as_index. rewrite (NativeKernelLinearMembers.convert_index _ Index).
    expose_source. apply pass_begin. expose_source.
    eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    rewrite Mark. apply resting.
  - intro digit.
    cbv beta.
    lazymatch goal with |- context [in_any_order _ ?us _ _] =>
      let head := eval hnf in us in
      let args := lazymatch head with ?first :: ?tail =>
           let rest := eval hnf in tail in
           lazymatch rest with ?second :: _ => constr:([first;second]) end end in
      change us with args
    end.
    assert (Order : digit mod 2 = 0 \/ digit mod 2 = 1)
      by (pose proof (Nat.mod_upper_bound digit 2 ltac:(discriminate)); lia).
    unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
    assert (Read : lookup d L = Some (Cell 0 (P.read_object w s poly))).
    { unfold L,factor_cells,expression_cells.
      do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
    assert (Get : fetch L (NativeCxxValue.member (P.item_at d 0 j) NativeKernelLinear.F_coefficient)
              = Some (V_wide cf)).
    { eapply NativeCxxLogic.fetch_member; [exact (P.read_item _ _ _ _ _ _ _ _ Read At)|reflexivity]. }
    destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out].
    all: eexists; split.
    1,3: expose_source.
    1: do 2 (eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
    1: eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|expose_source].
    1,2: apply pass_order; intro d0.
    1,2: eapply NativeUnrTablePathConvertScope.arguments_in_order with (rs:=centered_args ty cf);
      constructor; [intro h; apply resting|]; constructor; [|constructor]; intro h;
      expose_source; eapply pass_load; [exact Get|reflexivity|reflexivity|expose_source];
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Wide));
      apply resting.
    + intros v h. apply resting.
    + intros v h. expose_source.
      do 2 (eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
      eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|apply resting].
Qed.
