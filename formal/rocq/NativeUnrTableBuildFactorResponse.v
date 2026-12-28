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
From CppL Require Import NativeUnrTableBuildMonomials NativeUnrTableBuildFactor
  NativeUnrTableBuildFactorCalls NativeUnrTableBuildFactorFlow NativeUnrTableBuildFactorResult NativeUnrTableBuildReturn NativeUnrTableBuildWrapBound NativeUnrScope.
From CppL Require NativeUnrTableClientRoute NativeUnrTablePathGuard NativeKernelLinearMembers.
From CppL Require Import NativeUnrTablePathCoverage NativeUnrTablePathFind.
Module P := NativeUnrTablePathValue.
From CppL Require NativeKernelLogic NativeKernelRing Semantics NativeUnrTableValueLookup.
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
Local Abbreviation choices i := (turn (actual i)).
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).


(* Both the fast path and the two loops take back the same #443 loan.
   The read and expression cells outlive the returned factor. *)
Theorem factor_response : forall i origin initial policy es sigma own held K M c
    n a term ty f key d w s poly g rs b ret D cq t fs j route cf ds limits G budget St prior ts L result,
  let N := expression_cells M d w s poly g rs 0 in let env := prepared_env a term ty n f key in
  let k := factor_callback env ret d w j route in
  let node := response_point (actual i) sigma own held k K result 0 in
  let at_reply := (sigma,ends k K (State L b) result) in
  owed i -> fit (environment i) -> NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  S d < c -> nth_error (fst poly) j = Some (fs,cf) -> fits_wide cf ->
  natural_table T_terms D cq 0 t (map fst rs) -> holds_terms (memory (blocks D)) t rs ->
  NativeUnrTablePathGuard.followed initial es node ->
  through_call i origin (table_reply i policy) es at_reply -> client_at i node at_reply ->
  P.variable_result i ds limits G budget St prior w s (fst poly) j fs cf ts rs
    a N c es (State L b) result ->
  exists R, L = expression_cells R d w s poly g rs 0 /\
    NativeKernelLinearMembers.moved a M R /\ NativeCxxLogic.below d R /\
    NativeKernelLinear.level_at R a budget /\
    exists base tau tag ys status,
      let next := match status with
        | Normal CNext => after_operand env ret d w route
        | _ => factor_exit env ret d w route end in
      bound_path i base tau own next K origin initial (expression_cells R d w s poly tag ys 0) status /\
      (status <> Normal CNext -> exists answer, status = NativeUnrTableValueLookup.cache_answer answer /\
        (early_value answer \/ exists e, answer = Thrown e)) /\
      (status = Normal CNext ->
        exists ix U full tree,
        result = Normal (as_index ix) /\ NativeKernelLinear.builder_at R a ds limits G budget U /\
        accounted U /\ value_growth 0 St U /\ value_growth 0 prior U /\ fits_index ix /\
        NativeKernelLinear.eventually (fun fuel =>
          Linear.variable (signature_of ds) (body_of ds) G (S (max_term_depth limits)) fuel St w s fs) (U,ix) /\
        ys = insert_at (NativeKernelLinear.below_count ix rs) (ix,operand_amount route w cf) rs /\
        natural_table T_terms full cq 0 tree (map fst ys) /\ holds_terms (memory (blocks full)) tree ys /\
        progress_at ds limits G prior w s (fst poly) (S j) U
          (ts ++ [(ix,Linear.centered w cf)])
          (insert_at (NativeKernelLinear.below_count ix rs) (ix,Linear.centered w cf) rs)).
Proof.
  intros * Ow Fit Below Model Ty Away OK Early Position Wide Table Kept Reached Run At Outcome.
  destruct (NativeKernelLinearMembers.builder_cell ds limits G M a budget St Model) as [old Look].
  pose proof (Below _ _ Look) as Low.
  unfold N,expression_cells in Outcome.
  destruct (P.restore_local i ds limits G budget St prior w s (fst poly) j fs cf ts rs
    a _ c es L b result (S d) _ ltac:(lia) Outcome) as (R1 & E1 & Step).
  destruct (P.restore_local i ds limits G budget St prior w s (fst poly) j fs cf ts rs
    a _ c es R1 b result d _ Low Step) as (R & E2 & Post).
  assert (Heap : L = expression_cells R d w s poly g rs 0) by (rewrite E1,E2;reflexivity).
  destruct Post as (Moved & Time & Reply). cbn [memory next] in Moved,Time,Reply.
  assert (LowR : NativeCxxLogic.below d R).
  { destruct Moved as [cl ->]. now apply NativeCxxHeapLogic.below_update. }
  exists R. split; [exact Heap|]. split; [exact Moved|]. split; [exact LowR|].
  destruct result as [v|err].
  - destruct Reply as [(ix & U & Eq & Builder & Account & Grow & Total & Index & Event & Missing & Gather)
        |(err & Eq & Error & Level)].
    + split; [exact (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Builder)|].
      subst v.
      assert (Read : fetch R ty = Some (type_value w s)).
      { destruct Moved as [cl ->]. exact (NativeKernelLinearMembers.away_update a cl old M Look ty _ Away Ty). }
      unfold at_reply in Run,At. rewrite Heap in Run,At.
      destruct (write_operand i sigma own held R n a term ty f key d K w s poly g rs b ix ret
        D cq t fs j route cf ds limits G budget U Ow Fit LowR Builder Read OK
        ltac:(lia) Index Position Wide Table Kept Missing At)
        as (tau & tag & status & Written & New).
      pose proof (join_terms _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reached Run Written) as Joined.
      destruct status as [u|ex].
      * destruct u; try contradiction.
        destruct New as (full & tree & Natural & Holds).
        eexists. exists tau,tag,(insert_at (NativeKernelLinear.below_count ix rs) (ix,operand_amount route w cf) rs),(Normal CNext). split; [exact Joined|].
        split; [contradiction|]. intros _. exists ix,U,full,tree.
        exact (conj eq_refl (conj Builder (conj Account (conj Grow (conj Total (conj Index
          (conj Event (conj eq_refl (conj Natural (conj Holds Gather)))))))))).
      * eexists. exists tau,tag,rs,(Thrown ex). split; [exact Joined|].
        split; [|discriminate]. intros _. exists (Thrown ex). split; [reflexivity|right;now exists ex].
    + split; [exact Level|].
      destruct (factor_failed i policy sigma own held L n a term ty f key d K w j route b
        (Normal v) ret origin initial es (or_introl (ex_intro _ err (conj (f_equal Normal Eq) Error)))
        Reached Run At) as (u & Path & Bad & Fail).
      exists policy,sigma,g,rs,u. rewrite <- Heap.
      destruct u as [[]|]; first [exfalso; apply Bad; reflexivity | split; [exact Path|split; [intros _;exact Fail|contradiction]]].
  - destruct Reply as (_ & Cause & Level). split; [exact Level|].
    destruct (factor_failed i policy sigma own held L n a term ty f key d K w j route b
      (Thrown err) ret origin initial es (or_intror (ex_intro _ err (conj eq_refl Cause)))
      Reached Run At) as (u & Path & Bad & Fail).
    exists policy,sigma,g,rs,u. rewrite <- Heap.
    destruct u as [[]|]; first [exfalso; apply Bad; reflexivity | split; [exact Path|split; [intros _;exact Fail|contradiction]]].
Qed.
