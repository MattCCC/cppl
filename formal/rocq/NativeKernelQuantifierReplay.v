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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma spent_mask : forall M i g, without [at_cell i] (spent_heap M i g) = Some (spent_heap M i g).
Proof.
  intros. unfold spent_heap,at_cell. cbn [without].
  rewrite (assign_here false i g VMoved [] VMoved VMoved M eq_refl). reflexivity.
Qed.

Lemma quant_trials : forall E sc env M j a i g w s P triple,
  type_resolves sc -> quant_local env M a i w s ->
  spending_reads (fact_arg E sc env quant_type) (fact_arg E sc env (quant_action triple))
    (quant_name sc env) (State (quant_heap M i g P) j) (at_cell i) (spent_heap M i g)
    (RVal (enc_ty (TInt w s))).
Proof.
  intros * Resolve Local.
  destruct (local_reads env M a i w s g P Local) as [Get After].
  pose proof (proj1 Local) as Names.
  split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  split;[destruct triple;reflexivity|].
  split;[exact (quant_object sc env _ j a i Names)|].
  split;[exact (quant_mask M i g P)|].
  split;[intros d;exact (proj2 (quant_type_read E sc env _ a i w s Resolve Names After) d j)|].
  split;[reflexivity|].
  intros d. exact (proj2 (quant_type_read E sc env _ a i w s Resolve Names Get) d j).
Qed.

Lemma quant_after : forall E sc env M j a i g w s v,
  type_resolves sc -> quant_local env M a i w s ->
  forall t r, moved_result M i g j v t r ->
  spending_post (fact_arg E sc env quant_type) (quant_name sc env) (at_cell i)
    (spent_heap M i g) (RVal (enc_ty (TInt w s))) t.
Proof.
  intros * Resolve Local [N k] r [Mem _]. cbn in Mem. subst N.
  pose proof (proj1 Local) as Names.
  split;[exact (quant_object sc env _ k a i Names)|].
  split;[exact (spent_mask M i g)|].
  assert (Get : fetch (spent_heap M i g) a = Some (V_int w s)).
  { unfold spent_heap. rewrite fetch_there by exact (proj1 (proj2 Local)). exact (proj2 (proj2 Local)). }
  intros d. exact (proj2 (quant_type_read E sc env _ a i w s Resolve Names Get) d k).
Qed.

Lemma quant_moves : forall E sc env triple, free false (fact_args E sc env (quant_args triple)) = false.
Proof. intros. destruct triple; reflexivity. Qed.

Theorem quant_agreement : forall E sc env M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  type_resolves sc -> quant_local env M a i w s ->
  @same_depth_orders rv E (fact_args E sc env (quant_args triple)) (State (quant_heap M i g P) j).
Proof.
  intros * B L W Fit Resolve Local. unfold same_depth_orders. rewrite quant_moves.
  exact (spending_agreement rv E _ _ _ _ _ _ _ _ _
    (quant_trials E sc env M j a i g w s P triple Resolve Local)
    (quant_action_spec E sc env M j a i g w s P triple B L W Fit Resolve Local)
    (quant_after E sc env M j a i g w s _ Resolve Local)).
Qed.
