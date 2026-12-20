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
From CppL Require Import NativeKernelVectorCalls.
From CppL Require Import NativeKernelBoundReader NativeKernelVectorReaders.
From CppL Require Import NativeKernelVectorReplay NativeKernelValues NativeKernelTypes NativeKernelFloatingFields NativeKernelFloatingCells.
From CppL Require Import NativeKernelRoundingArguments NativeKernelTwoEvaluations
  NativeKernelHalfSpacing NativeKernelStickyBit NativeKernelRecursiveExits.
From CppL Require FloatCell.
Import FloatingHints ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition rne_values n k s := [half_value n k;exact_rv n k s].
Definition rne_output n k s := VInt (KU 128) (FloatCell.rne_j (n / 2 ^ k)%Z (exact_half n k s)).

Lemma rne_inputs : forall E sc env M j n k s,
  below j M -> shift_resolves sc -> rounding_locals env M n k s ->
  let us := fact_args E sc env rne_args in
  contracts M j nothing us (map (@eq rv) (rne_values n k s)) /\ all_spent us = [].
Proof.
  intros * B Scope Locals us. split;[|reflexivity].
  change (contracts M j nothing [fact_arg E sc env half_spacing;fact_arg E sc env sticky_test]
    [eq (half_value n k);eq (exact_rv n k s)]).
  constructor.
  - intros m Le. exists (Returned (State M m) (half_value n k)).
    split;[exact (half_return E sc env M m n k s Scope Locals)|].
    exact (conj eq_refl (conj (le_n _) eq_refl)).
  - constructor;[|constructor]. intros m Le.
    exact (sticky_pure E sc env M m n k s (below_later _ _ _ B Le) Locals).
Qed.

Lemma rne_result : forall E M j n k s, below j M ->
  (0 <= n < 2 ^ 128)%Z -> (0 <= k < 128)%Z ->
  pure (kernel E rne_target (rne_values n k s)) M j (yields (rne_output n k s)) nothing.
Proof.
  intros * B N K. pose proof (shift_bounds n k ltac:(lia) ltac:(lia)).
  exact (rne_j_spec E (half_value n k) (exact_rv n k s) (KU 128) (n / 2 ^ k)%Z
    (exact_half n k s) M j B eq_refl eq_refl ltac:(lia)).
Qed.

Theorem rne_orders : forall E sc env M j n k s,
  below j M -> shift_resolves sc -> rounding_locals env M n k s ->
  let us := fact_args E sc env rne_args in
  let Q := returns M j (yields (rne_output n k s)) in
  let X := returns M j nothing in
  wp (recursive_source E sc env rne_target rne_args) Q X (State M j) /\
  all_orders us (kernel E rne_target) Q X (State M j).
Proof.
  intros * B Scope Locals us Q X.
  destruct (rne_inputs E sc env M j n k s B Scope Locals) as [Args Clean].
  eapply (argument_orders rv E us (kernel E rne_target));[exact Args|exact Clean| |].
  - intros m rs Le Values. apply argument_values in Values. subst rs.
    destruct Locals as [N [K _]].
    eapply wp_pure;[exact (rne_result E M m n k s (below_later _ _ _ B Le) N K)| |].
    + intros h r L V. exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le L) V)).
    + intros h e L Bad. contradiction.
  - intros h e L Bad. contradiction.
Qed.
