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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Definition outer_prediction E f env M n i es :=
  exists p, forall m, outer_choice E f env i es m -> predicted_call M n p m.

Theorem last_prediction : forall id f i es env M n E, In (id,f) kernel_functions ->
  below n M -> last_ready id f i es env M -> outer_prediction E f env M n i es.
Proof.
  intros * Owner B [Site (Q & X & Data)].
  pose proof (fun j (Le : n <= j) => check_site_orders _ _ _ _ _ _ _ _ Owner Site Data E j
    (below_later _ _ _ B Le)) as All.
  pose proof (outer_pure E f env i es M n Q X (proj1 (All n (le_n n)))
    (fun j Le => proj2 (All j Le))) as Runs.
  destruct Data as [w s c t g Input|pos obj c u P Input|w s P Input].
  - exists (Some (RVal (result_select w s c t g))). intros m Plan.
    exact (predict_encoded M n _ m (Runs m Plan)).
  - exists (encoded_prediction enc_of_prop (condition_value c pos u P)). intros m Plan.
    exact (predict_computed _ _ _ _ M n m (Runs m Plan)).
  - exact (motive_prediction E f env M n w s P Input B).
Qed.

Theorem substitution_prediction : forall id f i es E env M,
  In (id,f) kernel_functions -> substitution_ready id f i es env M ->
  exists p, forall n, below n M ->
    forall m, outer_choice E f env i es m -> predicted_call M n p m.
Proof.
  intros * Owner [H|H].
  - destruct (NativeKernelQuantifiedSafety.typed_runs id f i es E env M Owner H) as [o [Checked Runs]].
    exists (encoded_prediction enc_of_prop o).
    intros n B m [->|(order & run & Plan & ->)].
    + exact (predict_computed _ _ _ _ _ _ _ (Checked n B)).
    + apply (predict_computed _ enc_of_prop prop_fits o M n), NativeCxxOrderBridge.pure_begun. intros j Le.
      exact (Runs order run (arrangement_permutation _ _ _ _ Plan) Plan j (below_later _ _ _ B Le)).
  - destruct (paired_site_result id f i es E env M H) as [o Orders].
    exists (encoded_prediction enc_of_prop o).
    intros n B m [->|(order & run & Plan & ->)].
    + exact (predict_computed _ _ _ _ _ _ _ (proj1 (Orders n B))).
    + apply (predict_computed _ enc_of_prop prop_fits o M n), NativeCxxOrderBridge.pure_begun. intros j Le.
      exact (proj2 (proj2 (Orders j (below_later _ _ _ B Le)) order
        (arrangement_permutation _ _ _ _ Plan)) run Plan).
Qed.

Theorem typed_prediction : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> typed_call id f i es env M ->
  outer_prediction E f env M n i es.
Proof.
  intros * Owner B [Sub|Last].
  - destruct (substitution_prediction id f i es E env M Owner Sub) as [p Calls].
    exists p. exact (Calls n B).
  - exact (last_prediction id f i es env M n E Owner B Last).
Qed.

Lemma copied_prediction : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> copied_input id f i es env M ->
  outer_prediction E f env M n i es.
Proof.
  intros * Owner B [Site (c & b & Args & Frame)].
  apply filter_In in Site as [Pred _].
  pose proof (fun j (Le : n <= j) => predicate_call_orders id f i es Owner Pred E env M j c b
    (below_later _ _ _ B Le) Args Frame) as All.
  exists (Some (RVal (enc_of_prop (pred c b)))). intros m Plan.
  exact (predict_prop M n _ m (outer_pure E f env i es M n _ _ (proj1 (All n (le_n n)))
    (fun j Le => proj2 (All j Le)) m Plan)).
Qed.

Theorem outer_returns : forall E f env M n i es, outer_prediction E f env M n i es ->
  forall m k s t x y, outer_choice E f env i es m -> outer_choice E f env i es k ->
    ends m (State M n) (Returned s x) -> ends k (State M n) (Returned t y) ->
    x = y /\ memory s = M /\ memory t = M /\ n <= next s /\ n <= next t.
Proof.
  intros * [p Calls] m k s t x y L R Left Right.
  destruct (predict_result _ _ _ _ _ _ (Calls m L) Left) as [A [B C]].
  destruct (predict_result _ _ _ _ _ _ (Calls k R) Right) as [D [G H]].
  repeat split;congruence.
Qed.
