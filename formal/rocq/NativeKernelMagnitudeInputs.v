From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckExits NativeKernelMagnitudeSites NativeKernelMagnitudeTotal NativeKernelBitPartition NativeKernelBitReturns NativeKernelBitScope NativeKernelBitSites NativeKernelBracedInteger NativeKernelStaticMovePartition NativeKernelStaticMoveReturns NativeKernelStaticMoveOperands NativeKernelStaticMoveSites NativeKernelCheckNodeOrders NativeKernelCheckPlans NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Definition signed_slot env M name z :=
  exists p, cell_named env name p /\ fetch M p = Some (V_wide z) /\ fits_wide z.

Lemma magnitude_invoked : forall E sc env (M : heap) x p, x <> "std::is_same_v" ->
  cell_named env x p -> forall d j, act (fact_arg E sc env (magnitude_of x)) d (State M j) =
    kernel E magnitude_id [RLoc p] d (State M j).
Proof.
  intros * Ne Name d j. destruct (named_cell E sc env M x p Ne Name) as [Keep Read].
  unfold magnitude_of,fact_arg,argument_role in *; cbn [operand_of act] in *.
  rewrite eval_function. cbn [filter roles_in]. rewrite Keep.
  cbn [negb modes_for argument_units].
  cbn [operands interfere concerned kind role_of names_object operand_of in_turn act].
  unfold chain at 1. rewrite Read. reflexivity.
Qed.

Lemma magnitude_arg : forall E sc env M n name z, below n M ->
  name <> "std::is_same_v" -> signed_slot env M name z ->
  argument_contract M n nothing (fact_arg E sc env (magnitude_of name)) (eq (abs_wide z)).
Proof.
  intros * B Ne [p [Name [Get Fit]]] j Le.
  destruct (magnitude_normal E (RLoc p) z M j (below_later _ _ _ B Le) Get Fit) as [h [L [m End]]].
  exists (Returned (State M h) (abs_wide z)). split.
  - exists m. intros d D. rewrite (magnitude_invoked E sc env M name p Ne Name). exact (End d D).
  - exact (conj eq_refl (conj L eq_refl)).
Qed.

Definition division_inputs env M x y q r :=
  signed_slot env M "numerator" x /\ signed_slot env M "denominator" y /\
  cell_named env "quotient" (at_cell q) /\ cell_named env "rest" (at_cell r).

Definition division_values x y q r :=
  [abs_wide x;abs_wide y;RLoc (at_cell q);RLoc (at_cell r)].

Lemma division_arguments : forall E sc env M n x y q r, below n M ->
  division_inputs env M x y q r ->
  let us := fact_args E sc env division_args in
  contracts M n nothing us (map (@eq rv) (division_values x y q r)) /\ all_spent us = [].
Proof.
  intros * B [Num [Den [Quot Rem]]].
  destruct (named_cell E sc env M "quotient" (at_cell q) ltac:(discriminate) Quot) as [KQ Q].
  destruct (named_cell E sc env M "rest" (at_cell r) ltac:(discriminate) Rem) as [KR R].
  cbv zeta. unfold division_args,fact_args,call_roles. cbn [roles_in]. rewrite KQ,KR.
  split; [|reflexivity]. constructor.
  - exact (magnitude_arg E sc env M n "numerator" x B ltac:(discriminate) Num).
  - constructor;[exact (magnitude_arg E sc env M n "denominator" y B ltac:(discriminate) Den)|].
    constructor; [|constructor;[|constructor]]; apply fixed_argument; intros j Le; exists 0; intros; [apply Q|apply R].
Qed.
