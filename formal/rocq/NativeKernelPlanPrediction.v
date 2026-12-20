From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConditionGoals NativeKernelConditionChildren NativeKernelConditionFields NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelRightReads NativeKernelMotiveOrders NativeKernelCleanActions NativeKernelSpendingOrders NativeKernelCheckOutcomes NativeKernelCheckPartition NativeKernelCheckPlans NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelAllSiteCases NativeKernelReturningSites NativeKernelComparisonExits NativeKernelComparisonRuns NativeKernelConversionSupply NativeKernelComparisonSites NativeKernelComparisonPlans NativeKernelCheckExits NativeKernelPredicateRuns NativeKernelClassifiedSites NativeKernelCondition NativeKernelPredicateDispatch NativeKernelPredicateSites NativeKernelNanPartition NativeKernelEqualityExits NativeKernelEqualitySchedules NativeKernelCheckedOperands.
From CppL Require Import NativeKernelMotiveExact NativeKernelPredictedCalls NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelPredicateLiteral NativeKernelDynamicSchedule NativeKernelDynamicParts NativeKernelNanLocals NativeKernelScaleSites NativeKernelNanSites NativeKernelNanTests NativeKernelNanPlans NativeKernelNanCases NativeKernelPredicatePartition NativeKernelScalePartition NativeKernelPredicateSelection.
From CppL Require Import NativeKernelMotivePrediction.
From CppL Require Import NativeKernelOuterPrediction.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Definition plan_prediction E f env M n i es mode :=
  exists p, forall m, checked_plan E f env i es mode m -> predicted_call M n p m.

Lemma outer_plan_prediction : forall E f env M n i es,
  outer_prediction E f env M n i es -> plan_prediction E f env M n i es (TableMode None).
Proof.
  intros * [p Calls]. exists p. intros m Plan.
  exact (Calls m (proj1 (outer_plans E f env i es m) Plan)).
Qed.

Lemma fixed_plan_prediction : forall E f env M n i es mode r,
  (forall m, checked_plan E f env i es mode m ->
    forall j, n <= j -> pure m M j (eq r) only_allocation) ->
  plan_prediction E f env M n i es mode.
Proof.
  intros * All. exists (Some r). intros m Plan.
  exact (predict_value M n r m (All m Plan n (le_n n))).
Qed.

Theorem table_prediction : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> checked_ready id f i es env M ->
  exists mode, checked_input id f i es env M mode /\ plan_prediction E f env M n i es mode.
Proof.
  intros * Owner B [[Rows|Typed]|[Copied|[F [Site Args]]]].
  - destruct (classified_outcomes id f i es E env M n Owner B Rows) as [mode Good].
    destruct (nested_plans _ _ _ _ _ _ _ _ Good) as [r All].
    exists (TableMode (Some mode)). split;[exact Rows|].
    exact (fixed_plan_prediction E f env M n i es (TableMode (Some mode)) r All).
  - exists (TableMode None). split;[now left|]. apply outer_plan_prediction.
    exact (typed_prediction id f i es E env M n Owner B Typed).
  - exists (TableMode None). split;[now right|]. apply outer_plan_prediction.
    exact (copied_prediction id f i es E env M n Owner B Copied).
  - destruct (parameter_plans id f i es E env M n F Owner B Site Args) as [r All].
    exists (ParameterMode F). split;[now split|].
    exact (fixed_plan_prediction E f env M n i es (ParameterMode F) r All).
Qed.

Theorem checked_prediction : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> comparison_ready id f i es env M ->
  exists mode, comparison_mode id f i es env M mode /\ checked_coverage E f env i es mode /\
    plan_prediction E f env M n i es mode.
Proof.
  intros * Owner B [[Early|[Site [F [P Input]]]]|[Site [F [P Input]]]].
  - destruct (table_prediction id f i es E env M n Owner B Early) as [mode [Data Good]].
    exists mode. split;[left;now left|]. split;[apply coverage_complete|exact Good].
  - exists (ParameterMode F). split;[left;right;split;[exact Site|now exists P]|].
    split;[apply coverage_complete|].
    exact (fixed_plan_prediction E f env M n i es (ParameterMode F) _
      (row_equation_plan id f i es E env M n F P Owner Site B Input)).
  - exists (ParameterMode F). split;[right;split;[exact Site|now exists P]|].
    split;[apply coverage_complete|].
    exact (fixed_plan_prediction E f env M n i es (ParameterMode F) _
      (row_comparison_plan id f i es E env M n F P Owner Site B Input)).
Qed.

Theorem prediction_posts : forall E f env M n i es mode,
  plan_prediction E f env M n i es mode ->
  forall m k, checked_plan E f env i es mode m -> checked_plan E f env i es mode k ->
  forall s x, ends m (State M n) (Returned s x) ->
    (forall t y, ends k (State M n) (Returned t y) -> x = y /\ memory s = memory t) /\
    (forall t e, ends k (State M n) (Raised t e) -> only_allocation e).
Proof.
  intros * [p All] m k First Second s x Left. split.
  - intros t y Right. destruct (predict_unique _ _ _ _ _ _ _ _ _ _
      (All m First) (All k Second) Left Right) as [Same [Mem _]]. now split.
  - intros t e Right. exact (predict_storage _ _ _ _ _ _ _ _ _ _
      (All m First) (All k Second) Left Right).
Qed.
