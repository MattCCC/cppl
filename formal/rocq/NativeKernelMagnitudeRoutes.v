From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckExits NativeKernelMagnitudeLifetime NativeKernelMagnitudePartition NativeKernelMagnitudeLocals NativeKernelMagnitudeResults NativeKernelMagnitudeTiming NativeKernelMagnitudeOrders NativeKernelMagnitudeClock NativeKernelMagnitudeInputs NativeKernelMagnitudeSites NativeKernelMagnitudeTotal NativeKernelBitPartition NativeKernelBitReturns NativeKernelBitScope NativeKernelBitSites NativeKernelBracedInteger NativeKernelStaticMovePartition NativeKernelStaticMoveReturns NativeKernelStaticMoveOperands NativeKernelStaticMoveSites NativeKernelCheckNodeOrders NativeKernelCheckPlans NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConditionGoals NativeKernelConditionChildren NativeKernelConditionFields NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition division_route E sc k m :=
  m = recursive_source E sc (division_names k) long_division_id division_args \/
  exists order run, arranged rv (fact_args E sc (division_names k) division_args) order run /\
    m = (fun d s => run (kernel E long_division_id) d
      (if free false (fact_args E sc (division_names k) division_args)
       then NativeCxxOrderBridge.begun (fact_args E sc (division_names k) division_args) s else s)).

Theorem division_routes : forall E sc M k x y,
  below k M -> fits_wide x -> fits_wide y -> y <> 0%Z ->
  exists j, k+4 <= j /\ forall m, division_route E sc k m ->
    ends (scoped_division x y m) (State M k) (Returned (State M j) (magnitude_values x y)).
Proof.
  intros * B X Y NZ. pose proof (division_frame M k x y B X Y NZ) as Pre.
  destruct (division_final E sc _ _ _ _ _ _ _ _ _ _ _ Pre) as [j [Bound End]].
  destruct Pre as [Low [_ [_ [_ Inputs]]]].
  exists j. split;[exact Bound|]. intros m Route. apply division_unwind.
  destruct Route as [->|(order & run & Plan & ->)];[exact End|].
  exact (division_return E sc _ _ _ x y _ _ _ _ Low Inputs End order run Plan).
Qed.

Theorem division_twice : forall E D sc M k x y a b,
  below k M -> fits_wide x -> fits_wide y -> y <> 0%Z ->
  fits_wide a -> fits_wide b -> b <> 0%Z ->
  exists j l, k+4 <= j /\ j+4 <= l /\
    forall m r, division_route E sc k m -> division_route D sc j r ->
    ends (chain (scoped_division x y m) (fun u =>
      chain (scoped_division a b r) (fun v => NativeCxxMachine.ret (u,v)))) (State M k)
      (Returned (State M l) (magnitude_values x y,magnitude_values a b)).
Proof.
  intros * B X Y NZ A C Ne.
  destruct (division_routes E sc M k x y B X Y NZ) as [j [First R]].
  destruct (division_routes D sc M j a b (below_later k j M B ltac:(lia)) A C Ne) as [l [Second S]].
  exists j,l. split;[exact First|]. split;[exact Second|].
  intros m r Left Right. destruct (R m Left) as [d F], (S r Right) as [h G].
  exists (d+h). intros t T. unfold chain. rewrite (F t ltac:(lia)),(G t ltac:(lia)). reflexivity.
Qed.

Theorem division_site_unwinds : forall id f i es E M k x y,
  In (id,f) kernel_functions -> In (i,es) (division_sites id f) ->
  below k M -> fits_wide x -> fits_wide y -> y <> 0%Z ->
  let env := division_names k in
  let us := entry_roles E (kernel E) f env es in
  exists j, k+4 <= j /\
    ends (scoped_division x y (row_source E f env i es)) (State M k)
      (Returned (State M j) (magnitude_values x y)) /\
    forall order, Permutation order us ->
      (exists run, arranged rv us order run) /\
      forall run, arranged rv us order run ->
        ends (scoped_division x y (fun d s => run (kernel E i) d
          (if free false us then NativeCxxOrderBridge.begun us s else s))) (State M k)
          (Returned (State M j) (magnitude_values x y)).
Proof.
  intros * Owner Site B X Y NZ.
  destruct (division_shape _ _ _ _ Owner Site) as [-> ->]. intros env us.
  destruct (division_routes E (scope_of f) M k x y B X Y NZ) as [j [Bound All]].
  exists j. split;[exact Bound|]. split;[apply All;now left|].
  intros order Perm. split;[now apply every_order|].
  intros run Plan. apply All. right. exists order,run. now split.
Qed.
