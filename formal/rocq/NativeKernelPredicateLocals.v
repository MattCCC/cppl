From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
From CppL Require Import NativeKernelIndexedRead.
From CppL Require Import NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeTypeAdmission NativeKernelOutsideCall NativeKernelLimitsPartition NativeKernelBracedInteger NativeKernelIntegerFactoryNames NativeKernelIntegerFactoryLiterals NativeKernelBoxedField NativeKernelPremiseHeap NativeKernelTypes NativeKernelValues NativeKernelTrees NativeKernelFactSteps NativeKernelFactorySupply NativeKernelFactoryLeaves NativeKernelFactoryTypeCalls NativeKernelRecursiveExits.
From CppL Require Import NativeKernelPredicateSites.
From CppL Require Import NativeKernelPredicateNames.
From CppL Require Import NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelPredicateFields NativeKernelPairSlot.
From CppL Require Import NativeKernelComparisonInputs.
From CppL Require Import NativeKernelConditionLiteral NativeKernelPrimitiveVector.
From CppL Require Import NativeKernelNegativeEquality NativeKernelCondition.
From CppL Require Import NativeKernelPredicateDispatch NativeKernelSubscriptOperands.
From CppL Require Import NativeKernelPredicateRuns NativeKernelSizes.
From CppL Require NativeKernelLinear.
From CppL Require Import NativeKernelNegatedPlaces.
From CppL Require Import NativeKernelNegatedChain NativeKernelIndexSiteFrames NativeKernelIndexInterleave NativeKernelIntegerFactoryFrame.
From CppL Require Import NativeCxxParameterCell.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition condition_names a t p : environment :=
  [("primitive",BObj RPtr p);("term",BObj RPtr t);("positive",BObj (RInt KBool) a)].
Definition condition_names_at j := condition_names (at_cell j) (at_cell (S j)) (at_cell (S (S j))).
Definition condition_cells M j b q h :=
  extended (extended (extended (State M j) (VBool b)) (VPtr (Some q))) (VPtr h).

Definition with_condition b q h (k : environment -> exec rv) :=
  with_cell (VBool b) (fun a =>
    with_cell (VPtr (Some q)) (fun t =>
      with_cell (VPtr h) (fun p => k (condition_names a t p)))).

Lemma close_condition : forall M j b q h k P X,
  pure (k (condition_names_at j)) (memory (condition_cells M j b q h)) (S (S (S j))) P X ->
  pure (with_condition b q h k) M j P X.
Proof. intros. apply close_pure_cell,close_pure_cell,close_pure_cell. exact H. Qed.

Lemma condition_clear : forall j,
  primitive_clear (condition_names_at j) /\ assoc "kBoolean" (condition_names_at j) = None.
Proof.
  intros. split;[|reflexivity].
  repeat (apply primitive_binding;[reflexivity|]). intros x o H. reflexivity.
Qed.

Lemma condition_store : forall M j b q h, below j M ->
  let st := condition_cells M j b q h in
  extends M (memory st) /\ below (S (S (S j))) (memory st).
Proof.
  intros * B st. pose proof (below_extended (State M j) (VBool b) B) as A.
  pose proof (below_extended _ (VPtr (Some q)) A) as T.
  split;[|exact (below_extended _ (VPtr h) T)].
  eapply extends_trans;[exact (parameter_extends _ _ (VBool b) B)|].
  eapply extends_trans;[exact (parameter_extends _ _ (VPtr (Some q)) A)|].
  exact (parameter_extends _ _ (VPtr h) T).
Qed.

Lemma condition_slots : forall M j b q h, below j M ->
  let env := condition_names_at j in
  let N := memory (condition_cells M j b q h) in
  positive_local env N b /\
  cell_named env "term" (at_cell (S j)) /\ fetch N (at_cell (S j)) = Some (VPtr (Some q)) /\
  cell_named env "primitive" (at_cell (S (S j))) /\ fetch N (at_cell (S (S j))) = Some (VPtr h).
Proof.
  intros * B env N. pose proof (below_extended (State M j) (VBool b) B) as A.
  pose proof (below_extended _ (VPtr (Some q)) A) as T.
  pose proof (parameter_extends _ _ (VPtr h) T) as Last.
  split.
  - exists (at_cell j). split;[exists (RInt KBool);now left|].
    eapply fetch_extends;[|exact Last].
    eapply fetch_extends;[|exact (parameter_extends _ _ (VPtr (Some q)) A)]. apply fetch_here.
  - split;[exists RPtr;now left|]. split.
    + eapply fetch_extends;[|exact Last]. apply fetch_here.
    + split;[exists RPtr;now left|apply fetch_here].
Qed.
