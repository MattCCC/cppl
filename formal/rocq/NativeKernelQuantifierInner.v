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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma quant_inner_exact : forall E sc env M j a i g w s P triple,
  type_resolves sc -> quant_local env M a i w s ->
  forall order run, arranged rv (fact_args E sc env (quant_tail triple)) order run ->
  forall d, let st := State (quant_heap M i g P) j in
    run (kernel E (quant_inner triple)) d st =
      act (fact_arg E sc env (quant_action triple)) d st.
Proof.
  intros * Resolve Local order run Plan d st.
  destruct (local_reads env M a i w s g P Local) as [Get After].
  assert (K : kind (fact_arg E sc env (quant_first triple)) = Name \/
              kind (fact_arg E sc env (quant_first triple)) = Action).
  { destruct triple;[now left|now right]. }
  assert (No : spent (fact_arg E sc env (quant_first triple)) = []) by (destruct triple;reflexivity).
  pose proof (proj1 Local) as Names.
  pose proof (quant_move_read E sc env (quant_heap M i g P) j a i Names) as R.
  assert (L : reads_now (act (fact_arg E sc env (quant_first triple))) st (quant_value triple a w s)).
  { intros h. exact (proj2 (quant_first_read E sc env _ a i w s triple Resolve Names Get) h j). }
  pose proof (quant_roles E sc env M a i w s triple Local) as Roles.
  rewrite Roles in Plan. rewrite (simple_pair_exact _ _ _ _ _ _ L R order run Plan).
  unfold quant_action,fact_arg,argument_role. cbn [operand_of act]. rewrite eval_function.
  change (kernel E (quant_inner triple) [quant_value triple a w s;RMove (at_cell i)] d st =
    operands E false (fact_args E sc env (quant_tail triple)) (kernel E (quant_inner triple)) d st).
  rewrite Roles. symmetry.
  refine (masked_pair_exact rv E (fact_arg E sc env (quant_first triple)) (fact_arg E sc env moved_p)
    (quant_name sc env) st (at_cell i) (spent_heap M i g)
    (quant_value triple a w s) (RMove (at_cell i)) K eq_refl No eq_refl
    (quant_object sc env (quant_heap M i g P) j a i Names) (quant_mask M i g P) _
    (quant_whole _ _ _ _ triple After) L R (kernel E (quant_inner triple)) d).
  intros h. exact (proj2 (quant_first_read E sc env _ a i w s triple Resolve Names After) h j).
Qed.

Definition paired_arguments E sc env triple (inner : evaluation rv) :=
  [fact_arg E sc env quant_type;
   replay_operand (fact_arg E sc env (quant_action triple)) (inner (kernel E (quant_inner triple)))].

Definition quant_nested E sc env triple (m : exec rv) :=
  exists first inner second outer,
    arranged rv (fact_args E sc env (quant_tail triple)) first inner /\
    arranged rv (paired_arguments E sc env triple inner) second outer /\
    m = outer (kernel E universal_id).

Theorem nested_available : forall E sc env triple first,
  Permutation first (fact_args E sc env (quant_tail triple)) ->
  exists inner, arranged rv (fact_args E sc env (quant_tail triple)) first inner /\
    forall second, Permutation second (paired_arguments E sc env triple inner) ->
    exists outer, arranged rv (paired_arguments E sc env triple inner) second outer /\
      quant_nested E sc env triple (outer (kernel E universal_id)).
Proof.
  intros * Perm. destruct (every_order rv _ _ Perm) as [inner A].
  exists inner. split;[exact A|]. intros second Reorder.
  destruct (every_order rv _ _ Reorder) as [outer B].
  exists outer. split;[exact B|]. exists first,inner,second,outer. now split;[|split].
Qed.
