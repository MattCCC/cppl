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
From CppL Require Import NativeKernelPlanPrediction.
From CppL Require Import NativeKernelScanInputs.
From CppL Require Import NativeKernelRowInputs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Theorem nested_inputs : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> nested_ready id f (i,es) env M ->
  exists r, factory_inputs E (scope_of f) env M n i es r.
Proof.
  intros * Owner Site Fresh [[Float [Clear [p [F [Read TypeAt]]]]]|[Int [Clear [p [q [w [s [R Z]]]]]]]].
  - pose proof (multiple_site _ _ _ _ Owner Site) as Size.
    apply in_app_iff in Float as [First|Second].
    + exact (float_row_inputs id f i es E env M n p F Owner First Fresh Read Clear Size).
    + destruct (TypeAt (typed_extra _ _ _ Second)) as [q Live].
      exact (typed_row_inputs id f i es E env M n p q F Second Fresh Read Clear Live Size).
  - exact (integer_row_inputs id f i es E env M n p q w s Int Fresh R Clear Z
      (multiple_site _ _ _ _ Owner Site)).
Qed.

Theorem monotonicity_inputs : forall id f i args E env M n p F,
  In (id,f) kernel_functions -> In (i,args) (mono_sites id f) ->
  below n M -> fmt_read env M p F -> operator_clear env ->
  exists r, factory_inputs E (scope_of f) env M n i args r.
Proof.
  intros * Owner Site B R C.
  destruct (mono_at_site _ _ _ _ Owner Site) as [-> All].
  destruct (All F) as [ps [t [u Check]]].
  destruct (mono_input_sound _ _ _ _ _ _ Check) as (es & x & y & -> & Parts & Left & Right & Len).
  exists (mono_result F ps t u),(mono_values p ps t u).
  exact (mono_source E _ _ _ _ _ _ _ _ _ _ _ _ B R C Parts Left Right Len).
Qed.

Theorem classified_inputs : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> classified_ready id f (i,es) env M ->
  exists r, factory_inputs E (scope_of f) env M n i es r.
Proof.
  intros * Owner Site Fresh [Rows|[Call [Clear [p [F Read]]]]].
  - exact (nested_inputs id f i es E env M n Owner Site Fresh Rows).
  - exact (monotonicity_inputs id f i es E env M n p F Owner Call Fresh Read Clear).
Qed.

Theorem first_checked_prediction : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> post_ready id f i es env M -> outer_prediction E f env M n i es.
Proof.
  intros * Owner Site B [Rows|Typed].
  - destruct (classified_inputs id f i es E env M n Owner Site B Rows) as [r Ready].
    exact (factory_prediction E f env M n i es r Ready n (le_n n)).
  - exact (typed_prediction id f i es E env M n Owner B Typed).
Qed.
