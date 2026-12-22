From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckExits NativeKernelMagnitudeOrders NativeKernelMagnitudeClock NativeKernelMagnitudeInputs NativeKernelMagnitudeSites NativeKernelMagnitudeTotal NativeKernelBitPartition NativeKernelBitReturns NativeKernelBitScope NativeKernelBitSites NativeKernelBracedInteger NativeKernelStaticMovePartition NativeKernelStaticMoveReturns NativeKernelStaticMoveOperands NativeKernelStaticMoveSites NativeKernelCheckNodeOrders NativeKernelCheckPlans NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConditionGoals NativeKernelConditionChildren NativeKernelConditionFields NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps
  NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma magnitude_timed : forall E sc env M n name z, below n M ->
  name <> "std::is_same_v" -> signed_slot env M name z ->
  timed_operand M n (fact_arg E sc env (magnitude_of name)) (abs_wide z,2).
Proof.
  intros * B Ne [p [Name [Get Fit]]] j Le.
  destruct (magnitude_ticks E (RLoc p) z M j (below_later _ _ _ B Le) Get Fit) as [m End].
  exists m. intros d D. rewrite (magnitude_invoked E sc env M name p Ne Name). exact (End d D).
Qed.

Definition division_times x y q r :=
  [(abs_wide x,2);(abs_wide y,2);(RLoc (at_cell q),0);(RLoc (at_cell r),0)].

Lemma division_timed : forall E sc env M n x y q r, below n M ->
  division_inputs env M x y q r ->
  Forall2 (timed_operand M n) (fact_args E sc env division_args) (division_times x y q r).
Proof.
  intros * B [Num [Den [Quot Rem]]].
  destruct (named_cell E sc env M "quotient" (at_cell q) ltac:(discriminate) Quot) as [KQ Q].
  destruct (named_cell E sc env M "rest" (at_cell r) ltac:(discriminate) Rem) as [KR R].
  unfold division_args,fact_args,call_roles. cbn [roles_in]. rewrite KQ,KR.
  constructor;[exact (magnitude_timed E sc env M n "numerator" x B ltac:(discriminate) Num)|].
  constructor;[exact (magnitude_timed E sc env M n "denominator" y B ltac:(discriminate) Den)|].
  constructor; [|constructor;[|constructor]]; intros j Le; exists 0; intros;
    cbn [snd fst]; rewrite Nat.add_0_r; [apply Q|apply R].
Qed.

Theorem division_return : forall E sc env M n x y q r t a,
  below n M -> division_inputs env M x y q r ->
  ends (recursive_source E sc env long_division_id division_args) (State M n) (Returned t a) ->
  let us := fact_args E sc env division_args in
  forall order run, arranged rv us order run ->
    ends (run (kernel E long_division_id))
      (if free false us then begun us (State M n) else State M n) (Returned t a).
Proof.
  intros * B Inputs [d End] us order run Plan.
  assert (Source : exists order' run', arranged rv us order' run' /\
    ends (run' (kernel E long_division_id))
      (if free false us then begun us (State M n) else State M n) (Returned t a)).
  { destruct (free false us) eqn:F.
    - destruct (operands_arranged rv E us (kernel E long_division_id) (State M n)
        (proj1 (free_unspent us) F)) as (order' & run' & Plan' & Same).
      exists order', run'. split; [exact Plan'|]. exists d. intros h D.
      rewrite <- Same. exact (End h D).
    - exists us, (in_turn false us). split; [apply source_order|]. exists d. intros h D.
      pose proof (raw_return _ E us (passive_arguments kernel_names kernel_global kernel_layout E
        kernel_tables (kernel E) sc env division_args) (kernel E long_division_id)
        h (State M n) t a (End h D)) as R.
      rewrite F in R. exact R. }
  destruct Source as (order' & run' & Plan' & [d' Other]).
  assert (Start : exists m, n <= m /\
    (if free false us then begun us (State M n) else State M n) = State M m).
  { unfold begun. destruct (free false us); [destruct (interfere us)|];
      cbn [memory next]; eexists; (split; [|reflexivity]); lia. }
  destruct Start as (m & Le & Eq). rewrite Eq in Other |- *.
  pose proof (division_timed E sc env M n x y q r B Inputs) as Timed.
  destruct (timed_evaluation rv _ _ _ Plan M n _ Timed m (kernel E long_division_id) Le) as [d2 Ordered].
  destruct (timed_evaluation rv _ _ _ Plan' M n _ Timed m (kernel E long_division_id) Le) as [d3 Same].
  exists (d' + d2 + d3). intros h H. rewrite Ordered by lia. rewrite <- Same by lia. apply Other. lia.
Qed.
