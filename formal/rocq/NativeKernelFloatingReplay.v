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

(* Whatever the order in which the three operands are evaluated, the call is
   reached with the same values in the same store, at every depth and for every
   outcome: the names decide nothing and the list is the only action. *)
Theorem floating_order_exact : forall A E sc env M j two o c ps N vs,
  moving_input env two o c ps -> pulls M ps N vs ->
  forall order run, arranged A (fact_args E sc env (floating_arguments two)) order run ->
  forall k d, run k d (State M j) = k (floating_values o c vs) d (State N j).
Proof.
  intros * Input Seq order run Plan k d.
  pose proof (floating_single E sc env two o c ps Input) as One.
  destruct Input as (Name & Given & Names).
  rewrite (floating_roles_exact E sc env two o Name) in Plan.
  rewrite (single_action_order A _ _ _ Plan One k d (State M j)).
  unfold floating_roles,floating_name,floating_type. cbn [in_turn]. unfold chain at 1.
  rewrite (operator_name_inert E sc env o Name d (State M j)). cbv beta iota zeta.
  unfold chain at 1. rewrite (type_name_inert E sc env c Given (proj1 Names) d (State M j)).
  cbv beta iota zeta. unfold chain at 1. unfold term_list.
  rewrite (list_move_replay E sc env _ _ (moving_operands E sc env two ps Names) M N vs Seq j d).
  reflexivity.
Qed.

Theorem floating_replay : forall A E sc env M j two o c ps N vs,
  moving_input env two o c ps -> pulls M ps N vs ->
  forall order run, arranged A (fact_args E sc env (floating_arguments two)) order run ->
  forall k result, ends (run k) (State M j) result <->
    ends (k (floating_values o c vs)) (State N j) result.
Proof.
  intros * Input Seq order run Plan k result.
  pose proof (floating_order_exact A E sc env M j two o c ps N vs Input Seq order run Plan k) as Same.
  split;intros [h End];exists h;intros d Ge;[rewrite <- Same|rewrite Same];exact (End d Ge).
Qed.

Theorem floating_return : forall A E sc env M j two o c ps,
  moving_input env two o c ps ->
  let us := fact_args E sc env (floating_arguments two) in
  forall (k : list rv -> exec A) t y, ends (operands E false us k) (State M j) (Returned t y) ->
    forall order run, arranged A us order run -> ends (run k) (State M j) (Returned t y).
Proof.
  intros * Input us k t y Source order run Plan.
  destruct (floating_source_step A E sc env M j two o c ps Input k t y Source)
    as (N & vs & Seq & Done).
  exact (proj2 (floating_replay A E sc env M j two o c ps N vs Input Seq
    order run Plan k (Returned t y)) Done).
Qed.

Theorem floating_both_orders : forall A E sc env M j two o c ps N vs,
  moving_input env two o c ps -> pulls M ps N vs ->
  let us := fact_args E sc env (floating_arguments two) in
  forall l r left right, arranged A us l left -> arranged A us r right ->
  forall k result, ends (left k) (State M j) result <-> ends (right k) (State M j) result.
Proof.
  intros * Input Seq us l r left right L R k result.
  pose proof (floating_replay A E sc env M j two o c ps N vs Input Seq) as Both.
  exact (iff_trans (Both _ _ L k result) (iff_sym (Both _ _ R k result))).
Qed.
