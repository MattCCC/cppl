From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxHeapLogic NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelQuantifierPartition NativeKernelQuantifierSites NativeKernelPropositions NativeKernelSubstitution NativeKernelConnectiveConstructors NativeKernelFactoryTypeCalls NativeKernelBoxedField NativeKernelSpendingOrders NativeKernelCleanActions NativeKernelCleanInterleave NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeKernelRowOwners.
From CppL Require Import CheckedSubstitution.
From CppL Require Import NativeKernelExistentialSite.
From CppL Require Import NativeKernelExistentialReads.
From CppL Require Import NativeKernelGoalShift.
From CppL Require Import NativeKernelExistentialOrders NativeKernelMaskedExact NativeKernelLateReplay NativeKernelMemberOrders.
From CppL Require Import NativeKernelExistentialNested.
From CppL Require Import NativeKernelNanPartition NativeKernelExistentialFinish NativeKernelExistentialSchedule.
From CppL Require Import NativeKernelExistentialPartition NativeKernelDynamicParts NativeKernelDynamicSchedule NativeKernelNanPlans NativeKernelNanLocals NativeKernelNanSites NativeKernelNanTests NativeKernelBitSites NativeKernelBitScope NativeKernelIntegerFactoryNames NativeKernelBracedInteger.
From CppL Require Import NativeKernelRowEqualitySites.
From CppL Require Import NativeKernelRowEqualityNames.
From CppL Require Import NativeKernelBracedEquality.
From CppL Require Import Semantics Typing.
From CppL Require Import NativeKernelNegationEquality NativeKernelDivisionEquality.
From CppL Require Import NativeKernelRemainingFive NativeKernelFromTypesSite NativeKernelFromTypesVerified NativeKernelFactoryLists NativeKernelConversionLists NativeKernelFactoryTypeCalls NativeKernelScheduledTruth NativeKernelScheduledExpressions.
From CppL Require Import NativeKernelConversionSupply NativeKernelConversionPlans NativeKernelComparisonSites NativeKernelEqualitySchedules NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelCheckPlans NativeKernelCheckExits NativeKernelEqualityPartition NativeKernelEqualityExits.
From CppL Require Import NativeKernelMaskedOperand NativeKernelManyMoves NativeKernelManyOrders NativeKernelObservedMoves.
From CppL Require Import NativeKernelStepOperands NativeKernelThreeActions.
From CppL Require Import NativeKernelFloatingClock NativeKernelMovingValues.
From CppL Require Import NativeKernelMovingLists.
From CppL Require Import NativeKernelFloatingSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma list_ends : forall E sc env two ps M N vs,
  move_names env two ps -> pulls M ps N vs ->
  forall j, ends (act (fact_arg E sc env (term_list two))) (State M j)
    (Returned (State N j) (RVal (VInit vs))).
Proof.
  intros * Names Seq j. exists 0. intros d _.
  exact (list_move_replay E sc env _ _ (moving_operands E sc env two ps Names) M N vs Seq j d).
Qed.

Theorem floating_replay : forall A E sc env M j two o p F ps N vs,
  below j M -> moving_input env M two o p F ps -> pulls M ps N vs ->
  forall order run, arranged A (fact_args E sc env (floating_arguments two)) order run ->
  forall k result, ends (run k) (State M j) result <->
    ends (k (floating_values o F vs)) (State N (S j)) result.
Proof.
  intros * B (Name & Read & Names & Apart) Seq order run Plan k result.
  rewrite (floating_roles_exact E sc env two o Name) in Plan.
  pose proof (pulls_fresh _ _ _ _ Seq j B) as Fresh.
  pose proof (pull_format env M p F ps N vs Read Apart Seq) as After.
  exact (three_order_exits A _ _ _ _ _ Plan (State M j) _ _ _ (State N (S j))
    (State M (S j)) (State N j) (operator_name_inert E sc env o Name)
    (floating_type_time E sc env M j p F B Read)
    (list_ends E sc env two ps M N vs Names Seq (S j))
    (list_ends E sc env two ps M N vs Names Seq j)
    (floating_type_time E sc env N j p F Fresh After) k result).
Qed.

Theorem floating_return : forall A E sc env M j two o p F ps,
  below j M -> moving_input env M two o p F ps ->
  let us := fact_args E sc env (floating_arguments two) in
  forall (k : list rv -> exec A) t y, ends (operands E false us k) (State M j) (Returned t y) ->
    forall order run, arranged A us order run -> ends (run k) (State M j) (Returned t y).
Proof.
  intros * B Input us k t y Source order run Plan.
  destruct (floating_source_step A E sc env M j two o p F ps B Input k t y Source)
    as (N & vs & Seq & Done).
  exact (proj2 (floating_replay A E sc env M j two o p F ps N vs B Input Seq
    order run Plan k (Returned t y)) Done).
Qed.

Theorem floating_both_orders : forall A E sc env M j two o p F ps N vs,
  below j M -> moving_input env M two o p F ps -> pulls M ps N vs ->
  let us := fact_args E sc env (floating_arguments two) in
  forall l r left right, arranged A us l left -> arranged A us r right ->
  forall k result, ends (left k) (State M j) result <-> ends (right k) (State M j) result.
Proof.
  intros * B Input Seq us l r left right L R k result.
  pose proof (floating_replay A E sc env M j two o p F ps N vs B Input Seq) as Both.
  exact (iff_trans (Both _ _ L k result) (iff_sym (Both _ _ R k result))).
Qed.
