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
From CppL Require Import NativeKernelComparisonPlans.
From CppL Require Import NativeKernelComparisonRows.
From CppL Require Import NativeKernelComparisonRuns.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Definition comparison_ready id f i es env M :=
  equation_ready id f i es env M \/ (In (i,es) (comparison_sites id f) /\
    exists F P, comparison_input env M F i es P).

Definition comparison_mode id f i es env M mode :=
  equation_mode id f i es env M mode \/
  match mode with
  | ParameterMode F => In (i,es) (comparison_sites id f) /\ exists P, comparison_input env M F i es P
  | _ => False end.

Lemma comparison_ready_member : forall id f i es env M, comparison_ready id f i es env M ->
  In (i,es) (comparison_checked id f).
Proof.
  intros * [Earlier|[Site _]];apply in_or_app;
    [left;exact (equation_ready_member _ _ _ _ _ _ Earlier)|now right].
Qed.

Theorem row_comparison_plan : forall id f i es E env M n F P,
  In (id,f) kernel_functions -> In (i,es) (comparison_sites id f) ->
  below n M -> comparison_input env M F i es P ->
  forall m, checked_plan E f env i es (ParameterMode F) m ->
    forall j, n <= j -> pure m M j (eq (RVal (enc_of_prop P))) only_allocation.
Proof.
  intros * Owner Site B Input m [->|[route ->]] j Le.
  - exact (proj1 (proj2 (comparison_runs _ _ _ _ E _ _ _ _ _ Owner Site B Input)
      (fun _ _ => []) j Le)).
  - exact (proj2 (proj2 (comparison_runs _ _ _ _ E _ _ _ _ _ Owner Site B Input) route j Le)).
Qed.

Theorem comparison_exits : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> comparison_ready id f i es env M ->
  exists mode Q, comparison_mode id f i es env M mode /\ checked_coverage E f env i es mode /\
    forall m, checked_plan E f env i es mode m -> checked_exit M n Q m.
Proof.
  intros * Owner B [Earlier|[Site [F [P Input]]]].
  - destruct (equation_exits id f i es E env M n Owner B Earlier) as (mode & Q & Data & Plans & Run).
    exists mode,Q. split;[now left|]. exact (conj Plans Run).
  - exists (ParameterMode F),(eq (RVal (enc_of_prop P))).
    split;[right;split;[exact Site|now exists P]|]. split;[apply coverage_complete|].
    intros m Plan j Le. exact (pure_call_exit _ _ _ _ _
      (row_comparison_plan _ _ _ _ E _ _ _ _ _ Owner Site B Input m Plan j Le)
      (fun e H => or_introl H)).
Qed.

Theorem comparison_return_pair : forall id f i es E env M n F P,
  In (id,f) kernel_functions -> In (i,es) (comparison_sites id f) ->
  below n M -> comparison_input env M F i es P ->
  forall m k, checked_plan E f env i es (ParameterMode F) m ->
    checked_plan E f env i es (ParameterMode F) k ->
    forall j l t u x y, n <= j -> n <= l ->
      ends m (State M j) (Returned t x) -> ends k (State M l) (Returned u y) ->
      x = y /\ x = RVal (enc_of_prop P) /\ memory t = M /\ memory u = M /\
        j <= next t /\ l <= next u.
Proof.
  intros * Owner Site B Input m k L R j l t u x y J K [a Left] [b Right].
  pose proof (row_comparison_plan id f i es E env M n F P Owner Site B Input) as Run.
  destruct (Run m L j J) as [o [[c First] Post]].
  destruct (Run k R l K) as [v [[d Second] Last]].
  specialize (First (a+c) ltac:(lia)). specialize (Second (b+d) ltac:(lia)).
  rewrite (Left (a+c) ltac:(lia)) in First. rewrite (Right (b+d) ltac:(lia)) in Second.
  injection First as <-. injection Second as <-.
  destruct Post as [A [G X]]. destruct Last as [D [H Y]].
  repeat split;first [assumption|congruence].
Qed.
