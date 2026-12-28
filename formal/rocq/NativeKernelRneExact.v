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
From CppL Require Import NativeKernelRneOrders NativeKernelPairReplay
  NativeKernelSubscriptOperands.
From CppL Require FloatCell FloatRound.
Import FloatingHints ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma rne_replay : forall E sc env M j n k s,
  below j M -> shift_resolves sc -> rounding_locals env M n k s ->
  forall t r, ends (recursive_source E sc env rne_target rne_args)
    (State M j) (Returned t r) ->
  let us := fact_args E sc env rne_args in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E rne_target))
      (State M (S j)) (Returned t r).
Proof.
  intros * B Scope Locals t r Src.
  destruct (sticky_return E sc env M (S j) n k s (below_later _ _ _ B (Nat.le_succ_diag_r j)) Locals)
    as [h [Le Sticky]].
  exact (proj2 (pair_normal E sc env rne_target rne_args
    (fact_arg E sc env half_spacing) (fact_arg E sc env sticky_test) eq_refl
    (State M j) (State M h) (half_value n k) (exact_rv n k s) t r
    (half_return E sc env M (S j) n k s Scope Locals) Sticky
    (half_return E sc env M h n k s Scope Locals)
    (proj1 (same_tail_ends _ _ _ _ (rne_agreement E sc env M j n k s B Scope Locals) _) Src))).
Qed.

(* The call, or its operands in an order the platform may take, from the
   state the group begins them in. *)
Definition rne_run E sc env m :=
  m = recursive_source E sc env rne_target rne_args \/
  exists order run, arranged rv (fact_args E sc env rne_args) order run /\
    m = fun d s => run (kernel E rne_target) d (NativeCxxOrderBridge.begun (fact_args E sc env rne_args) s).

Theorem rne_exact : forall E sc env M j n k s,
  below j M -> shift_resolves sc -> rounding_locals env M n k s ->
  exists h, j <= h /\ forall m, rne_run E sc env m ->
    ends m (State M j) (Returned (State M h) (RVal (rne_output n k s))).
Proof.
  intros * B Scope L. destruct (proj1 (rne_orders E sc env M j n k s B Scope L))
    as [o [End Post]].
  destruct o as [[N h] r|t e| |];try contradiction.
  - destruct Post as [Eq [Le Value]]. unfold yields in Value. cbn in Eq. subst.
    exists h. split;[exact Le|]. intros m [-> | (order & run & Plan & ->)];[exact End|].
    exact (proj2 (rne_replay E sc env M j n k s B Scope L _ _ End
      order (arrangement_permutation _ _ _ _ Plan)) run Plan).
  - destruct Post as [_ [_ Bad]]. contradiction.
Qed.

Theorem rne_no_other_exit : forall E sc env M j n k s,
  below j M -> shift_resolves sc -> rounding_locals env M n k s ->
  forall m o, rne_run E sc env m -> ends m (State M j) o ->
  exists h, j <= h /\ o = Returned (State M h) (RVal (rne_output n k s)).
Proof.
  intros * B Scope L m o Run Final. destruct (rne_exact E sc env M j n k s B Scope L) as [h [Le All]].
  exists h. split;[exact Le|]. exact (same_end _ _ _ _ _ Final (All m Run)).
Qed.
