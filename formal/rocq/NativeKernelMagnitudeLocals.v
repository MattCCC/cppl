From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckExits NativeKernelMagnitudeResults NativeKernelMagnitudeTiming NativeKernelMagnitudeOrders NativeKernelMagnitudeClock NativeKernelMagnitudeInputs NativeKernelMagnitudeSites NativeKernelMagnitudeTotal NativeKernelBitPartition NativeKernelBitReturns NativeKernelBitScope NativeKernelBitSites NativeKernelBracedInteger NativeKernelStaticMovePartition NativeKernelStaticMoveReturns NativeKernelStaticMoveOperands NativeKernelStaticMoveSites NativeKernelCheckNodeOrders NativeKernelCheckPlans NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Definition division_names k : environment :=
  [("rest",BObj (RInt (KU 128)) (at_cell (k+3)));
   ("quotient",BObj (RInt (KU 128)) (at_cell (k+2)));
   ("denominator",BObj (RInt (KI 128)) (at_cell (k+1)));
   ("numerator",BObj (RInt (KI 128)) (at_cell k))].
Definition division_parameters M k x y : heap :=
  (k+1, Cell 0 (V_wide y)) :: (k, Cell 0 (V_wide x)) :: M.
Definition division_locals M k x y :=
  division_store (division_parameters M k x y) (k+2) (k+3) 0 0 0 0.
Definition division_written M k x y :=
  division_output (division_parameters M k x y) (k+2) (k+3) 0 0 x y.

Lemma division_local_reads : forall M k x y,
  fetch (division_locals M k x y) (at_cell k) = Some (V_wide x) /\
  fetch (division_locals M k x y) (at_cell (k+1)) = Some (V_wide y).
Proof.
  intros. unfold division_locals,division_store,division_parameters,fetch.
  cbn [at_cell root lookup]. repeat rewrite Nat.eqb_refl.
  repeat match goal with |- context [Nat.eqb ?a ?b] => rewrite (proj2 (Nat.eqb_neq a b) ltac:(lia)) end. now split.
Qed.

Lemma division_local_bound : forall M k x y, below k M ->
  below (k+4) (division_locals M k x y).
Proof.
  intros * B. unfold division_locals,division_store,division_parameters.
  repeat (apply below_cons;[|lia]). exact (below_later k (k+4) M B ltac:(lia)).
Qed.

Theorem division_frame : forall M k x y, below k M ->
  fits_wide x -> fits_wide y -> y <> 0%Z ->
  division_pre (division_names k) (division_parameters M k x y)
    (k+4) (k+2) (k+3) 0 0 x y 0 0.
Proof.
  intros * B X Y NZ. split;[now apply division_local_bound|].
  split;[lia|]. split;[lia|]. split;[exact NZ|].
  destruct (division_local_reads M k x y) as [A D].
  split.
  - exists (at_cell k). split; [exists (RInt (KI 128));now left|exact (conj A X)].
  - split.
    + exists (at_cell (k+1)). split;[exists (RInt (KI 128));now left|exact (conj D Y)].
    + split; exists (RInt (KU 128)); now left.
Qed.

Theorem local_division_orders : forall E sc M k x y,
  below k M -> fits_wide x -> fits_wide y -> y <> 0%Z ->
  let us := fact_args E sc (division_names k) division_args in
  exists j, k+4 <= j /\ signed_results (division_written M k x y) (k+2) (k+3) x y /\
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
    ends (run (kernel E long_division_id)) (State (division_locals M k x y) (k+5))
      (Returned (State (division_written M k x y) j) (RVal VUnit)).
Proof.
  intros * B X Y NZ us.
  destruct (division_all_orders E sc _ _ _ _ _ _ _ _ _ _ _ (division_frame M k x y B X Y NZ))
    as [j [Le [Signed All]]].
  exists j. split; [exact Le|]. split; [exact Signed|]. intros order Perm.
  destruct (All order Perm) as [Ex Run]. split; [exact Ex|]. intros run Plan.
  replace (k+5) with (S (k+4)) by lia. exact (Run run Plan).
Qed.
