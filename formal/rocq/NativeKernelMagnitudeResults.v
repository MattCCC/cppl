From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckExits NativeKernelMagnitudeTiming NativeKernelMagnitudeOrders NativeKernelMagnitudeClock NativeKernelMagnitudeInputs NativeKernelMagnitudeSites NativeKernelMagnitudeTotal NativeKernelBitPartition NativeKernelBitReturns NativeKernelBitScope NativeKernelBitSites NativeKernelBracedInteger NativeKernelStaticMovePartition NativeKernelStaticMoveReturns NativeKernelStaticMoveOperands NativeKernelStaticMoveSites NativeKernelCheckNodeOrders NativeKernelCheckPlans NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Lemma division_observed : forall M q r g h x y, q < r ->
  let D := division_output M q r g h x y in
  lookup q D = Some (Cell g (VInt (KU 128) (Z.abs x / Z.abs y)%Z)) /\
  lookup r D = Some (Cell h (VInt (KU 128) (Z.abs x mod Z.abs y)%Z)).
Proof.
  intros * L. unfold division_output,division_store. cbn [lookup].
  rewrite (proj2 (Nat.eqb_neq q r) ltac:(lia)),!Nat.eqb_refl. now split.
Qed.

Lemma division_other : forall M q r g h x y p,
  root p <> q -> root p <> r ->
  fetch (division_output M q r g h x y) p = fetch M p.
Proof.
  intros * Q R. unfold division_output,division_store,fetch. cbn [lookup].
  now rewrite (proj2 (Nat.eqb_neq _ _) Q),(proj2 (Nat.eqb_neq _ _) R).
Qed.

Definition signed_results M q r x y :=
  exists a b, fetch M (at_cell q) = Some (VInt (KU 128) a) /\
    fetch M (at_cell r) = Some (VInt (KU 128) b) /\
    (if xorb (x <? 0)%Z (y <? 0)%Z then (-a)%Z else a) = Z.quot x y /\
    (if (x <? 0)%Z then (-b)%Z else b) = Z.rem x y.

Theorem decoded_division : forall M q r g h x y, q < r -> y <> 0%Z ->
  signed_results (division_output M q r g h x y) q r x y.
Proof.
  intros * L NZ. destruct (division_observed M q r g h x y L) as [A B].
  exists (Z.abs x / Z.abs y)%Z,(Z.abs x mod Z.abs y)%Z. unfold fetch. cbn [at_cell root].
  rewrite A,B. split;[reflexivity|]. split;[reflexivity|].
  split;[symmetry;exact (signed_quotient x y NZ)|symmetry;exact (signed_remainder x y NZ)].
Qed.

Theorem division_final : forall E sc env M n q r g h x y u v,
  division_pre env M n q r g h x y u v ->
  let s := State (division_store M q r g h u v) n in
  exists j, n <= j /\
    ends (recursive_source E sc env long_division_id division_args) s
      (Returned (State (division_output M q r g h x y) j) (RVal VUnit)).
Proof.
  intros * Pre s.
  destruct (proj1 (division_orders E sc env M n q r g h x y u v Pre)) as [o [Run Post]].
  destruct o as [[N j] a| | |];try contradiction.
  destruct Post as [Heap [Le ->]]. cbn in Heap,Le. subst N. now exists j.
Qed.

Theorem division_all_orders : forall E sc env M n q r g h x y u v,
  division_pre env M n q r g h x y u v ->
  let s := State (division_store M q r g h u v) n in
  let us := fact_args E sc env division_args in
  exists j, n <= j /\ signed_results (division_output M q r g h x y) q r x y /\
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
    ends (run (kernel E long_division_id)) (if free false us then NativeCxxOrderBridge.begun us s else s)
      (Returned (State (division_output M q r g h x y) j) (RVal VUnit)).
Proof.
  intros * Pre s us. destruct (division_final E sc env M n q r g h x y u v Pre) as [j [Bound End]].
  destruct Pre as (B & L & R & NZ & Inputs).
  exists j. split;[exact Bound|]. split;[exact (decoded_division _ _ _ _ _ _ _ L NZ)|].
  intros order Perm. split;[now apply every_order|]. intros run Plan.
  exact (division_return E sc env _ n x y q r _ _ B Inputs End order run Plan).
Qed.
