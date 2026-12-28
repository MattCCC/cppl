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
From CppL Require Import NativeKernelPairReplay NativeCxxOrderBridge.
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

Lemma rne_agreement : forall E sc env M j n k s,
  below j M -> shift_resolves sc -> rounding_locals env M n k s ->
  same_tail (State M j) (recursive_source E sc env rne_target rne_args)
    (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables
       (kernel E) sc env None rne_target rne_args).
Proof.
  intros * B Scope Locals.
  destruct (sticky_return E sc env M (S j) n k s (below_later _ _ _ B (Nat.le_succ_diag_r j)) Locals)
    as [h [Le Sticky]].
  set (u := fact_arg E sc env half_spacing).
  set (v := fact_arg E sc env sticky_test).
  set (u' := value_unit E kernel_layout u (NativeCxxUnits.ByValue (RInt (KU 128)))).
  set (v' := value_unit E kernel_layout v (NativeCxxUnits.ByValue (RInt KBool))).
  assert (Half : forall m, ends (act u) (State M m) (Returned (State M m) (half_value n k)))
    by (intros; exact (half_return E sc env M _ n k s Scope Locals)).
  assert (Half' : forall m, ends (act u') (State M m) (Returned (State M m) (half_value n k))).
  { intros. apply integer_unit_end; [|apply Half].
    destruct Locals as [N [K _]]. pose proof (shift_bounds n k ltac:(lia) ltac:(lia)). range. }
  assert (Sticky' : ends (act v') (State M (S j)) (Returned (State M h) (exact_rv n k s))).
  { apply integer_unit_end; [destruct (exact_half n k s); reflexivity|exact Sticky]. }
  destruct (pair_at_depth rv u v _ _ _ _ (Half (S j)) Sticky (Half h)) as [m A].
  destruct (pair_at_depth rv u' v' _ _ _ _ (Half' (S j)) Sticky' (Half' h)) as [l C].
  destruct (operands_arranged rv E [u;v] (kernel E rne_target) (State M j) eq_refl)
    as (order1 & run1 & Plan1 & Run1).
  destruct (operands_arranged rv E [u';v'] (kernel E rne_target) (State M j) eq_refl)
    as (order2 & run2 & Plan2 & Run2).
  exists (m+l). intros d Large.
  change (operands E false [u';v'] (kernel E rne_target) d (State M j) =
          operands E false [u;v] (kernel E rne_target) d (State M j)).
  rewrite Run1, Run2.
  change (run2 (kernel E rne_target) d (State M (S j)) = run1 (kernel E rne_target) d (State M (S j))).
  rewrite (A _ _ Plan1), (C _ _ Plan2) by lia. reflexivity.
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
  rewrite (same_tail_wp _ _ _ _ (rne_agreement E sc env M j n k s B Scope Locals)).
  eapply (argument_orders rv E us (kernel E rne_target));[exact Args|exact Clean| |].
  - intros m rs Le Values. apply argument_values in Values. subst rs.
    destruct Locals as [N [K _]].
    eapply wp_pure;[exact (rne_result E M m n k s (below_later _ _ _ B Le) N K)| |].
    + intros h r L V. exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le L) V)).
    + intros h e L Bad. contradiction.
  - intros h e L Bad. contradiction.
Qed.
