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
From CppL Require Import NativeKernelCheckPlans NativeKernelCheckExits NativeKernelClassifiedSites NativeKernelPredicateRuns NativeKernelPredicateSites NativeKernelPredicateDispatch NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPropositions NativeKernelNanPartition.
From CppL Require Import NativeKernelCondition NativeKernelCheckedModes.
From CppL Require Import NativeKernelCheckedPosts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition checked_exit M n Q (m : exec rv) :=
  forall j, n <= j ->
    (exists o, ends m (State M j) o) /\ forall o, ends m (State M j) o -> valid_call_exit M j Q o.

Theorem checked_exits : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> checked_ready id f i es env M ->
  exists mode Q, checked_input id f i es env M mode /\ checked_coverage E f env i es mode /\
    forall m, checked_plan E f env i es mode m -> checked_exit M n Q m.
Proof.
  intros * Owner B Ready.
  destruct (checked_posts id f i es E env M n Owner B Ready)
    as (mode & Q & X & Input & Plans & Fail & Run).
  exists mode,Q. split;[exact Input|]. split;[exact Plans|].
  intros m Plan j Le. exact (pure_call_exit _ _ _ _ _ (Run m Plan j Le) Fail).
Qed.

Lemma checked_defined : forall M n Q m, checked_exit M n Q m -> forall j, n <= j ->
  ~ ends m (State M j) Undefined /\ ~ ends m (State M j) Terminated.
Proof.
  intros * Good j Le. destruct (Good j Le) as [_ All].
  split;intros Bad;pose proof (All _ Bad) as Fail;inversion Fail.
Qed.

Lemma checked_heap : forall M n Q m, checked_exit M n Q m -> forall j, n <= j ->
  (forall s r, ends m (State M j) (Returned s r) -> memory s = M /\ j <= next s /\ Q r) /\
  (forall s e, ends m (State M j) (Raised s e) ->
    memory s = M /\ j <= next s /\ substitution_fails e).
Proof.
  intros * Good j Le. destruct (Good j Le) as [_ All].
  split;intros s v End;pose proof (All _ End) as Post;inversion Post;subst;repeat split;assumption.
Qed.

Theorem checked_continuation : forall M n Q m, checked_exit M n Q m ->
  forall j t r, n <= j -> ends m (State M j) (Returned t r) ->
  below n M -> Q r /\ t = State M (next t) /\ below (next t) M.
Proof.
  intros * Good j t r Ge End B.
  destruct (proj1 (checked_heap _ _ _ _ Good j Ge) t r End) as [Mem [Later Post]].
  split;[exact Post|]. split;[destruct t;cbn in *;now subst|].
  exact (below_later _ _ _ B (Nat.le_trans _ _ _ Ge Later)).
Qed.
