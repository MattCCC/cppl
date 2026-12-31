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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Lemma multi_leaf : forall sc F i x y tail,
  infer_leaf sc F (ECall (EFunction i) (x::y::tail)) = None.
Proof. intros. destruct x;try reflexivity;destruct l;reflexivity. Qed.

Theorem float_scan_inputs : forall d E sc env M n p F i es a,
  below n M -> fmt_read env M p F -> operator_clear env ->
  (exists x y tail, es = x::y::tail) ->
  infer_tree (S d) sc F (ECall (EFunction i) es) = Some a ->
  factory_inputs E sc env M n i es (part_result p a).
Proof.
  intros * B Read Clear (x & y & tail & ->) Check.
  cbn [infer_tree] in Check. rewrite multi_leaf in Check.
  destruct (infer_parts _ _) as [args|] eqn:Parts;[|discriminate].
  destruct (inferred_parts_correct d E sc env M n p F _ _ B Read Clear Parts) as [Fit Ready].
  exists (map (part_result p) args). split;[exact Ready|].
  exact (proj2 (inferred_factory E M n p F i args a B (proj2 Read) Fit Check)).
Qed.

Theorem float_row_inputs : forall id f i es E env M n p F,
  In (id,f) kernel_functions -> In (i,es) (row_sites 16 id f) ->
  below n M -> fmt_read env M p F -> operator_clear env ->
  (exists x y tail, es = x::y::tail) ->
  exists r, factory_inputs E (scope_of f) env M n i es r.
Proof.
  intros * Owner Site B R C Size.
  destruct (whole_row 16 f (i,es)) eqn:Full.
  - assert (Good : In (i,es) (whole_sites 16 id f)) by (apply filter_In;now split).
    destruct (whole_checked _ _ _ _ _ Good F) as [a Scan].
    exists (part_result p a). exact (float_scan_inputs 16 E _ env M n p F i es a B R C Size Scan).
  - assert (Extra : In (i,es) (partial_rows 16 id f)).
    { apply filter_In. split;[exact Site|]. now rewrite Full. }
    destruct (partial_row_identity _ _ _ _ Owner Extra) as [-> ->].
    apply filter_In in Site as [_ Test]. destruct (row_checked _ _ _ _ Test F) as [args Check].
    destruct (disjunction_shape _ _ _ Check) as [P [Q ->]].
    destruct (inferred_parts_correct 16 E _ env M n p F _ _ B R C Check) as [Fits Inputs].
    apply Forall_cons_iff in Fits as [HP Rest]. apply Forall_cons_iff in Rest as [HQ _].
    exists (part_result p (PropPart (POr P Q))), (map (part_result p) [PropPart P;PropPart Q]).
    exact (conj Inputs (disjunction_factory E M n P Q B HP HQ)).
Qed.

Lemma typed_row_inputs : forall id f i es E env M n p q F,
  In (i,es) (NativeKernelTypedFloatSites.typed_sites id f) ->
  below n M -> fmt_read env M p F -> operator_clear env -> type_read env M q (TFloat F) ->
  (exists x y tail, es = x::y::tail) ->
  exists r, factory_inputs E (scope_of f) env M n i es r.
Proof.
  intros * Site B R C Get Size.
  destruct (typed_checked _ _ _ _ Site F) as [a Scan].
  exists (typed_result p q a).
  refine (scan_inputs (typed_atom (scope_of f) F) (typed_build F (TFloat F))
    E (scope_of f) env M n typed_fits (typed_result p q)
    (typed_atom_sound E _ env M n p q F (TFloat F) B R C Get)
    (typed_build_sound E M n p q F (TFloat F) B (proj2 R) (proj1 (proj2 Get)) (proj2 (proj2 Get)))
    16 i es a _ Scan).
  destruct Size as (x & y & tail & ->). unfold typed_atom. now rewrite multi_leaf.
Qed.

Lemma integer_row_inputs : forall id f i es E env M n p q w s,
  In (i,es) (integer_sites id f) -> below n M -> int_type_frame env M p w s ->
  primitive_clear env -> (needs_local f (i,es) = true -> zero_at env M q w s) ->
  (exists x y tail, es = x::y::tail) ->
  exists r, factory_inputs E (scope_of f) env M n i es r.
Proof.
  intros * Site B Frame Clear Local Size.
  destruct (guarded_site _ _ _ _ Site w s) as [a Check].
  pose proof (guarded_atom_valid E (scope_of f) env M n p q w s
    (needs_local f (i,es)) B Frame Clear Local) as Atom.
  pose proof (live_build E env M n p q w s B Frame) as Build.
  exists (int_result w s p q a).
  refine (scan_inputs _ _ _ _ _ _ _ _ _ Atom Build 16 i es a _ Check).
  destruct Size as (x & y & tail & ->).
  unfold guarded_atom. destruct (negb (needs_local f (i,x::y::tail)) && need_zero (scope_of f) (ECall (EFunction i) (x::y::tail))) eqn:Test;[reflexivity|].
  unfold integer_atom. destruct (variable_argument (ECall (EFunction i) (x::y::tail)));[destruct x|];reflexivity.
Qed.
