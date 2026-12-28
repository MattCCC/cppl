From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckExits NativeKernelMagnitudeTiming NativeKernelMagnitudeInputs NativeKernelMagnitudeSites NativeKernelMagnitudeTotal NativeKernelBitPartition NativeKernelBitReturns NativeKernelBitScope NativeKernelBitSites NativeKernelBracedInteger NativeKernelStaticMovePartition NativeKernelStaticMoveReturns NativeKernelStaticMoveOperands NativeKernelStaticMoveSites NativeKernelCheckNodeOrders NativeKernelCheckPlans NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Definition division_store M q r g h u v : heap :=
  (r, Cell h (VInt (KU 128) v)) :: (q, Cell g (VInt (KU 128) u)) :: M.

Definition division_output M q r g h x y :=
  division_store M q r g h (Z.abs x / Z.abs y)%Z (Z.abs x mod Z.abs y)%Z.

Definition division_pre env M n q r g h x y u v :=
  below n (division_store M q r g h u v) /\ q < r /\ r < n /\ y <> 0%Z /\
  division_inputs env (division_store M q r g h u v) x y q r.

Definition division_post M n q r g h x y (t : state) (a : rv) :=
  memory t = division_output M q r g h x y /\ n <= next t /\ a = RVal VUnit.

Lemma division_body : forall E env M n q r g h x y u v,
  division_pre env M n q r g h x y u v ->
  forall j, n <= j ->
  wp (kernel E long_division_id (division_values x y q r))
    (division_post M n q r g h x y) (fun _ _ => False) (State (division_store M q r g h u v) j).
Proof.
  intros * [B [L [R [NZ [[p [_ [_ X]]] [[b [_ [_ Y]]] _]]]]]] j Le.
  eapply (divide_magnitudes_spec E (abs_wide x) (abs_wide y) (Z.abs x) (Z.abs y) M j q r
    (division_post M n q r g h x y) (fun _ _ => False) g h u v).
  - exact (numerator_magnitude x X).
  - exact (denominator_magnitude y Y NZ).
  - exact L.
  - lia.
  - reflexivity.
  - reflexivity.
  - intros m Bound. exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le Bound) eq_refl)).
Qed.

Theorem division_orders : forall E sc env M n q r g h x y u v,
  division_pre env M n q r g h x y u v ->
  let us := fact_args E sc env division_args in
  let s := State (division_store M q r g h u v) n in
  let Q := division_post M n q r g h x y in
  wp (recursive_source E sc env long_division_id division_args) Q (fun _ _ => False) s /\
  all_orders us (kernel E long_division_id) Q (fun _ _ => False) s.
Proof.
  intros * Pre us s Q. pose proof Pre as [B [_ [_ [_ Inputs]]]].
  destruct (division_arguments E sc env _ n x y q r B Inputs) as [Args Clean].
  enough (Both : wp (operands E false us (kernel E long_division_id)) Q (fun _ _ => False) s /\
                 all_orders us (kernel E long_division_id) Q (fun _ _ => False) s).
  { split; [|exact (proj2 Both)].
    exact (proj2 (same_tail_wp _ _ _ _ (division_agreement E sc env _ n x y q r B Inputs) Q _)
      (proj1 Both)). }
  eapply (argument_orders rv E us (kernel E long_division_id));[exact Args|exact Clean| |].
  - intros j rs Le Values. apply argument_values in Values. subst rs.
    exact (division_body E env M n q r g h x y u v Pre j Le).
  - intros j e Le Fail. exact Fail.
Qed.
