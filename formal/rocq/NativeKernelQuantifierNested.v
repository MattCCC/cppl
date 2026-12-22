From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelDynamicSchedule.
From CppL Require Import NativeKernelDynamicParts.
From CppL Require Import NativeKernelNanLocals NativeKernelScaleSites NativeKernelRowOwners.
From CppL Require Import NativeKernelNanSites.
From CppL Require Import NativeKernelNanTests.
From CppL Require Import NativeKernelNanPlans NativeKernelNestedRowResults.
From CppL Require Import NativeKernelNanCases.
From CppL Require Import NativeKernelPredicatePartition NativeKernelScalePartition NativeKernelPredicateSelection NativeKernelCheckPartition.
From CppL Require Import NativeKernelNanPartition NativeKernelPairReplay NativeKernelTwoEvaluations NativeKernelBracedInteger NativeKernelRecursiveExits NativeKernelQuantifierMove.
From CppL Require Import NativeKernelQuantifierSites NativeKernelMaskedOperand.
From CppL Require Import NativeKernelQuantifierReads.
From CppL Require Import NativeKernelQuantifierTail NativeKernelFactoryTypeCalls.
From CppL Require Import NativeKernelQuantifierAction NativeKernelSpendingOrders NativeKernelSpendingTrials.
From CppL Require Import NativeKernelQuantifierReplay.
From CppL Require Import NativeKernelQuantifierFinish NativeKernelPredicateRuns.
From CppL Require Import NativeKernelQuantifierFrame.
From CppL Require Import NativeKernelQuantifierScope NativeKernelQuantifierPartition NativeKernelMaskedExact NativeKernelInnerReplay.
From CppL Require Import NativeKernelQuantifierInner.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Theorem nested_quant_orders : forall E sc env M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  type_resolves sc -> quant_local env M a i w s ->
  forall m, quant_nested E sc env triple m ->
  let st := State (quant_heap M i g P) j in
  let src := recursive_source E sc env universal_id (quant_args triple) in
  (exists h, forall d, h <= d -> src d st = m d st) /\
  wp m (outer_result M i g j triple w s P) (moved_exception M i g j) st.
Proof.
  intros * B L W Fit Resolve Local m (first & inner & second & outer & Left & Right & ->) st src.
  pose proof (quant_agreement E sc env M j a i g w s P triple B L W Fit Resolve Local) as Depth.
  pose proof (quant_inner_exact E sc env M j a i g w s P triple Resolve Local first inner Left) as Eq.
  pose proof (proj1 (local_reads env M a i w s g P Local)) as Get.
  assert (Read : reads_now (act (fact_arg E sc env quant_type)) st (RVal (enc_ty (TInt w s)))).
  { intros d. exact (proj2 (quant_type_read E sc env _ a i w s Resolve (proj1 Local) Get) d j). }
  destruct (nested_replay_moved rv E (fact_arg E sc env quant_type)
    (fact_arg E sc env (quant_action triple)) (inner (kernel E (quant_inner triple))) st _
    (quant_moves E sc env triple) Read Eq Depth) as [h Same].
  assert (Agrees : forall d, h <= d -> src d st = outer (kernel E universal_id) d st).
  { intros d Ge. unfold src,recursive_source. rewrite eval_function.
    exact (Same d Ge second outer Right (kernel E universal_id)). }
  split;[now exists h|].
  destruct (proj1 (quant_orders E sc env M j a i g w s P triple B L W Fit Resolve Local))
    as [o [[b End] Post]].
  exists o. split;[|exact Post]. exists (b+h). intros d Ge.
  rewrite <- (Agrees d ltac:(lia)). apply End;lia.
Qed.

Theorem nested_quant_frame : forall E sc M n a w s P triple,
  below n M -> fetch M a = Some (V_int w s) -> fits_width w -> prop_fits P ->
  type_resolves sc ->
  forall k : environment -> exec rv, let env := quant_env a (at_cell n) in
  quant_nested E sc env triple (k env) ->
  let src := fun names => recursive_source E sc names universal_id (quant_args triple) in
  (exists h, forall d, h <= d ->
    quantify_with a P src d (State M n) = quantify_with a P k d (State M n)) /\
  pure (quantify_with a P k) M n (eq (RVal (enc_of_prop (outer_prop triple w s P)))) only_allocation.
Proof.
  intros * B Get W Fit Resolve k env Plan src.
  pose proof (quant_parameter M n a w s B Get) as Local.
  destruct (nested_quant_orders E sc env M (S n) a n 0 w s P triple
    (below_later _ _ _ B (Nat.le_succ_diag_r n)) (Nat.lt_succ_diag_r n) W Fit Resolve Local
    (k env) Plan) as [[h Same] Post].
  split;[|apply release_moved;exact Post].
  exists h. intros d Ge. specialize (Same d Ge).
  unfold quantify_with,with_cell. cbn [next memory].
  unfold src. unfold env,quant_heap in Same. now rewrite Same.
Qed.
