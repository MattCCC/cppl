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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition move_operand (run : expr -> exec rv) e p :=
  forall M j d, run e d (State M j) = Some (Returned (State M j) (RMove p)).

Theorem list_pulls : forall E run es ps,
  Forall2 (move_operand run) es ps ->
  forall M j d t vs, argument_list E run es d (State M j) = Some (Returned t vs) ->
  exists N, t = State N j /\ pulls M ps N vs.
Proof.
  intros * Names.
  induction Names as [|e a es ps One Tail IH];intros M j d t vs Done.
  - cbn [argument_list] in Done. injection Done as <- <-. exists M. split;constructor.
  - cbn [argument_list] in Done. unfold chain at 1 in Done. rewrite One in Done.
    cbv beta iota zeta in Done. unfold chain at 1 in Done.
    destruct (obtain E (RMove a) d (State M j)) as [[s v| | |]|] eqn:Step;try discriminate.
    destruct (pull_effect E a M j d s v Step) as (L & -> & Part & _).
    cbv beta iota zeta in Done. unfold chain at 1 in Done.
    destruct (argument_list E run es d (State L j)) as [[u xs| | |]|] eqn:More;try discriminate.
    injection Done as <- <-.
    destruct (IH L j d u xs More) as (N & -> & Rest).
    exists N. split;[reflexivity|]. exact (pull_cons M a L v ps N xs Part Rest).
Qed.

Theorem pulls_list : forall E run es ps, Forall2 (move_operand run) es ps ->
  forall M N vs, pulls M ps N vs ->
  forall j d, argument_list E run es d (State M j) = Some (Returned (State N j) vs).
Proof.
  intros * Names.
  induction Names as [|e a es ps One Tail IH];intros M N vs Steps j d.
  - inversion Steps. reflexivity.
  - inversion Steps as [|? ? L v ? ? rest Part More];subst.
    cbn [argument_list]. unfold chain at 1. rewrite One.
    cbv beta iota zeta. unfold chain at 1. rewrite (Part E j d).
    cbv beta iota zeta. unfold chain at 1. rewrite (IH L N rest More j d). reflexivity.
Qed.

Definition kernel_eval E sc env :=
  NativeCxxSemantics.eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env.

Theorem list_move_effect : forall E sc env es ps,
  Forall2 (move_operand (kernel_eval E sc env)) es ps ->
  forall M j d t r, act (fact_arg E sc env (EList es)) d (State M j) = Some (Returned t r) ->
    exists N vs, t = State N j /\ r = RVal (VInit vs) /\ pulls M ps N vs.
Proof.
  intros * Names M j d t r Done.
  unfold fact_arg,argument_role in Done. cbn [operand_of act] in Done. rewrite eval_list in Done.
  change (chain (argument_list E (kernel_eval E sc env) es)
    (fun vs => NativeCxxMachine.ret (RVal (VInit vs))) d (State M j) = Some (Returned t r)) in Done.
  unfold chain in Done.
  destruct (argument_list E (kernel_eval E sc env) es d (State M j)) as [[s vs| | |]|] eqn:Run;
    try discriminate.
  injection Done as <- <-.
  destruct (list_pulls E _ es ps Names M j d s vs Run) as [N [-> Result]].
  exists N,vs. auto.
Qed.

Lemma list_move_replay : forall E sc env es ps,
  Forall2 (move_operand (kernel_eval E sc env)) es ps ->
  forall M N vs, pulls M ps N vs ->
  forall j d, act (fact_arg E sc env (EList es)) d (State M j) =
    Some (Returned (State N j) (RVal (VInit vs))).
Proof.
  intros * Names M N vs Steps j d.
  unfold fact_arg,argument_role. cbn [operand_of act]. rewrite eval_list.
  unfold chain at 1. unfold kernel_eval in Names.
  rewrite (pulls_list E _ es ps Names M N vs Steps j d). reflexivity.
Qed.
