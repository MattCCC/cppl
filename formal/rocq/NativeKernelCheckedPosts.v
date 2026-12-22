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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma copied_plans : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> copied_input id f i es env M ->
  exists Q, forall m, call_plan E f env i es None m -> forall j, n <= j ->
    pure m M j Q only_allocation.
Proof.
  intros * Owner B [Site (c & b & Args & Frame)].
  apply filter_In in Site as [Pred _].
  exists (states (pred c b)). intros m Plan j Le.
  pose proof (fun h (Ge : j <= h) => predicate_call_orders id f i es Owner Pred E env M h c b
    (below_later _ _ _ B (Nat.le_trans _ _ _ Le Ge)) Args Frame) as All.
  inversion Plan;subst.
  - exact (proj1 (All j (le_n j))).
  - apply NativeCxxOrderBridge.pure_begun. intros h Ge. destruct (All h Ge) as [_ Orders].
    apply (proj2 (Orders order (arrangement_permutation rv _ _ _ H))). exact H.
Qed.

Lemma parameter_plans : forall id f i es E env M n F,
  In (id,f) kernel_functions -> below n M -> In (i,es) (nan_sites id f) ->
  nan_bindings env M es F ->
  exists r, forall m, checked_plan E f env i es (ParameterMode F) m ->
    forall j, n <= j -> pure m M j (eq r) only_allocation.
Proof.
  intros * Owner B Site Args.
  destruct (nan_results id f i es E env M n F Owner Site B Args) as [r All].
  exists r. intros m [->|[route ->]] j Le.
  - exact (proj1 (All (fun _ _ => []) j Le)).
  - exact (proj2 (All route j Le)).
Qed.

Theorem checked_posts : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> checked_ready id f i es env M ->
  exists mode (Q : rv -> Prop) (X : exception_kind -> Prop),
    checked_input id f i es env M mode /\ checked_coverage E f env i es mode /\
    (forall e, X e -> substitution_fails e) /\
    forall m, checked_plan E f env i es mode m -> forall j, n <= j -> pure m M j Q X.
Proof.
  intros * Owner B [Early|[Copy|[F [Site Args]]]].
  - destruct (shared_posts id f i es E env M n Owner B Early)
      as (mode & Q & X & Input & Plans & Fail & Run).
    exists (TableMode mode),Q,X. split;[destruct mode;[exact Input|now left]|].
    split;[apply coverage_complete|]. now split.
  - destruct (copied_plans id f i es E env M n Owner B Copy) as [Q Run].
    exists (TableMode None),Q,only_allocation. split;[now right|].
    split;[apply coverage_complete|]. split;[intros;now left|exact Run].
  - destruct (parameter_plans id f i es E env M n F Owner B Site Args) as [r Run].
    exists (ParameterMode F),(eq r),only_allocation. split;[now split|].
    split;[apply coverage_complete|]. split;[intros;now left|exact Run].
Qed.
