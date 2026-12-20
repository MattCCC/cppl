From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckExits NativeKernelMagnitudePartition NativeKernelMagnitudeLocals NativeKernelMagnitudeResults NativeKernelMagnitudeTiming NativeKernelMagnitudeOrders NativeKernelMagnitudeClock NativeKernelMagnitudeInputs NativeKernelMagnitudeSites NativeKernelMagnitudeTotal NativeKernelBitPartition NativeKernelBitReturns NativeKernelBitScope NativeKernelBitSites NativeKernelBracedInteger NativeKernelStaticMovePartition NativeKernelStaticMoveReturns NativeKernelStaticMoveOperands NativeKernelStaticMoveSites NativeKernelCheckNodeOrders NativeKernelCheckPlans NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Lemma scope_normal : forall A v (k : place -> exec A) M N n j c r,
  ends (k (at_cell n)) (State ((n,Cell 0 v)::M) (S n))
    (Returned (State ((n,c)::N) j) r) ->
  ends (with_cell v k) (State M n) (Returned (State N j) r).
Proof.
  intros * [h End]. exists h. intros d D. unfold with_cell.
  cbn [next memory]. rewrite (End d D). cbn [release memory next]. now rewrite Nat.eqb_refl.
Qed.

Definition magnitude_values x y :=
  (VInt (KU 128) (Z.abs x / Z.abs y)%Z,VInt (KU 128) (Z.abs x mod Z.abs y)%Z).

Definition collect_division (m : exec rv) q r :=
  chain m (fun _ => chain (load q) (fun u =>
    chain (load r) (fun v => NativeCxxMachine.ret (u,v)))).

Lemma collected_values : forall m s M q r g h x y j, q < r ->
  ends m s (Returned (State (division_output M q r g h x y) j) (RVal VUnit)) ->
  ends (collect_division m (at_cell q) (at_cell r)) s
    (Returned (State (division_output M q r g h x y) j) (magnitude_values x y)).
Proof.
  intros * L [d Run]. destruct (division_observed M q r g h x y L) as [A B].
  exists d. intros k Le. unfold collect_division,chain. rewrite (Run k Le).
  cbv beta iota zeta delta [load fetch memory at_cell root]. rewrite A. cbn [current path_get version path contents]. now rewrite B.
Qed.

(* Observe both outputs before the two locals and two parameter cells leave scope. *)
Definition scoped_division x y m :=
  with_cell (V_wide x) (fun _ => with_cell (V_wide y) (fun _ =>
  with_cell (VInt (KU 128) 0) (fun q => with_cell (VInt (KU 128) 0) (fun r =>
    collect_division m q r)))).

Theorem division_unwind : forall M k x y m j,
  ends m (State (division_locals M k x y) (k+4))
    (Returned (State (division_written M k x y) j) (RVal VUnit)) ->
  ends (scoped_division x y m) (State M k) (Returned (State M j) (magnitude_values x y)).
Proof.
  intros * Run. pose proof (collected_values m _ (division_parameters M k x y) (k+2) (k+3)
    0 0 x y j ltac:(lia) Run) as Got.
  unfold scoped_division.
  apply (scope_normal _ _ _ _ _ _ _ (Cell 0 (V_wide x))).
  apply (scope_normal _ _ _ _ _ _ _ (Cell 0 (V_wide y))).
  apply (scope_normal _ _ _ _ _ _ _ (Cell 0 (VInt (KU 128) (Z.abs x / Z.abs y)%Z))).
  apply (scope_normal _ _ _ _ _ _ _ (Cell 0 (VInt (KU 128) (Z.abs x mod Z.abs y)%Z))).
  unfold division_locals,division_output,division_store,division_parameters in Got.
  replace (k+1) with (S k) in Got by lia. replace (k+2) with (S (S k)) in Got by lia.
  replace (k+3) with (S (S (S k))) in Got by lia.
  replace (k+4) with (S (S (S (S k)))) in Got by lia. exact Got.
Qed.
