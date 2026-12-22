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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition quantify_with a P (k : environment -> exec rv) :=
  with_cell (enc_of_prop P) (fun b => k (quant_env a b)).

Theorem quantify_frame : forall E sc M n a w s P triple,
  below n M -> fetch M a = Some (V_int w s) -> fits_width w -> prop_fits P ->
  type_resolves sc ->
  forall k : environment -> exec rv,
    let env := quant_env a (at_cell n) in
    predicate_run E sc env universal_id (quant_args triple) (k env) ->
    pure (quantify_with a P k) M n (eq (RVal (enc_of_prop (outer_prop triple w s P)))) only_allocation.
Proof.
  intros * B Get W Fit Resolve k env Plan.
  apply release_moved.
  pose proof (quant_parameter M n a w s B Get) as Local.
  destruct (quant_orders E sc env M (S n) a n 0 w s P triple
    (below_later _ _ _ B (Nat.le_succ_diag_r n)) (Nat.lt_succ_diag_r n) W Fit Resolve Local)
    as [Source Orders].
  unfold env in Plan. destruct Plan as [Eq|(order & run & Arr & Eq)];rewrite Eq;[exact Source|].
  apply NativeCxxOrderBridge.wp_begun. unfold NativeCxxOrderBridge.started. rewrite quant_moves.
  exact (proj2 (Orders order (arrangement_permutation _ _ _ _ Arr)) run Arr).
Qed.

Theorem quantified_body : forall E M n a w s P triple,
  below n M -> fetch M a = Some (V_int w s) -> fits_width w -> prop_fits P ->
  exists f, kernel_function (ints_quant triple) = Some f /\ fn_params f = quant_parameters /\
    fn_body f = Some (quant_stmt triple) /\ prop_fits (outer_prop triple w s P) /\
    forall k : environment -> exec rv, let env := quant_env a (at_cell n) in
    predicate_run E (scope_of f) env universal_id (quant_args triple) (k env) ->
    pure (quantify_with a P k) M n (eq (RVal (enc_of_prop (outer_prop triple w s P)))) only_allocation.
Proof.
  intros * B Get W Fit. destruct (quant_source triple) as (f & Find & Args & Code & Resolve).
  exists f. split;[exact Find|]. split;[exact Args|]. split;[exact Code|].
  split;[exact (quantified_fit w s P triple W Fit)|].
  exact (quantify_frame E (scope_of f) M n a w s P triple B Get W Fit Resolve).
Qed.
