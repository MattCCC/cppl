From Stdlib Require Import String List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelInterface NativeKernelSubtractExits NativeKernelSubtractDiagnostic NativeKernelSubtractReporting NativeKernelSubtractAgreement
  NativeKernelOrderedTableCopy NativeKernelSubtractCopy.
From CppL Require Import NativeKernelSubtractResources NativeKernelSubtractOutcome.
From CppL Require Import NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes.
From CppL Require Import NativeKernelAutomaticSubtract NativeKernelImagePacking NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationRetirement NativeKernelAllocationLog NativeKernelAllocationFrame NativeKernelNodeReservations NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelGrantPrefix NativeKernelCellTickets.
From CppL Require Import NativeKernelTableInventory NativeKernelCellGrants NativeKernelAllocationCoverage.
From CppL Require Import NativeKernelCloneInventory NativeKernelNodeAttempts NativeKernelAllocationPacking NativeKernelAllocationSnapshot NativeKernelAllocationImage NativeKernelAllocationReconcile NativeKernelImageNodes NativeKernelImageStorage NativeKernelExpressionImage NativeKernelImageSubtract NativeKernelNodeRetry.
From CppL Require Import NativeKernelCloneLog.
From CppL Require Import NativeKernelTicketDelta NativeKernelEntryHistory NativeKernelTableLedger NativeKernelPaidTraversal NativeKernelPaidLoop NativeKernelPaidReport NativeKernelLoggedClone.
From CppL Require Import NativeKernelPaidCopy NativeKernelEventCosts NativeKernelIssuedGrants.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Relative to a caller's event log, [local] lists every ticket still
   owned by the computation at the time its result is delivered. *)
Definition scoped_run initial trace final local :=
  arena_ok initial /\ replay_events initial trace = Some final /\
  owns_prefix final (active initial) local.

Theorem scoped_cost : forall initial trace final local,
  scoped_run initial trace final local ->
  length local + length trace = 2 * (serial final - serial initial) /\
  length local <= serial final - serial initial.
Proof.
  intros * [_ [Run Own]]. pose proof (local_conservation _ _ _ _ Run Own).
  pose proof (serial_exact _ _ _ Run). pose proof (grant_budget trace). lia.
Qed.

Theorem scoped_prefix : forall initial trace final local,
  scoped_run initial trace final local ->
  forall prefix suffix, trace = prefix ++ suffix ->
    exists mid held, scoped_run initial prefix mid held /\
      serial initial <= serial mid <= serial final /\
      length held <= serial final - serial initial.
Proof.
  intros * [Ok [Run Own]] prefix suffix Cut.
  destruct (prefix_cost _ _ _ _ Ok Run Own _ _ Cut)
    as (mid & held & Before & Live & Size & Clock & Bound).
  exists mid,held. split;[exact (conj Ok (conj Before Live))|lia].
Qed.

Theorem scoped_keeps : forall initial trace final local,
  scoped_run initial trace final local -> Forall (keeps (map fst (active initial))) trace.
Proof.
  intros * [Ok [Run Own]].
  exact (still_live_not_dropped _ _ _ _ Ok Run (prefix_member _ _ _ Own)).
Qed.

Theorem scoped_dispose : forall initial trace final local,
  scoped_run initial trace final local ->
  forall order, Permutation local order ->
    scoped_run initial (trace ++ relinquish order) (Arena (serial final) (active initial)) [].
Proof.
  intros * [Ok [Run Own]] order P.
  pose proof (release_all _ _ _ Own _ P) as End.
  split;[exact Ok|]. split.
  - rewrite replay_append,Run. exact End.
  - exact (owns_empty _ (replay_preserves _ _ _ (proj1 Own) End)).
Qed.

Theorem scoped_retirement : forall initial trace final,
  scoped_run initial trace final [] ->
  length trace = 2 * (serial final - serial initial) /\
  Forall (retired final) (issued trace) /\
  (forall id, In id (issued trace) ->
    forall later t, replay_events final later = Some t ->
    forall addr, arena_step t (DropBlock id addr) = None).
Proof.
  intros * [Ok [Run Own]]. pose proof (no_local_blocks _ _ Own) as Same.
  exact (conj (return_count _ _ _ Run Same)
    (conj (restored_retired _ _ _ Ok Run Same) (restored_stale _ _ _ Ok Run Same))).
Qed.

Theorem scoped_image : forall E low under owners log ids data im extra initial trace final local,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some initial -> scoped_run initial trace final local ->
  audit_events (log ++ trace) = Some final /\
  (forall prefix suffix, trace = prefix ++ suffix ->
    exists more, recorded_image E low under owners (log ++ prefix) ids data = Some (im,more)) /\
  (forall order, Permutation local order ->
    recorded_image E low under owners (log ++ trace ++ relinquish order) ids data = Some (im,extra)).
Proof.
  intros * Image Log [_ [Run Own]]. split.
  - unfold audit_events in *. now rewrite replay_append,Log.
  - exact (conj (live_during _ _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run Own)
      (live_after_unwind _ _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run Own)).
Qed.

Theorem scoped_recovery : forall E low under owners log ids data im extra initial trace final,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some initial -> scoped_run initial trace final [] ->
  recorded_image E low under owners (log ++ trace) ids data = Some (im,extra).
Proof.
  intros * Image Log [_ [Run Own]].
  exact (same_live_image _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run (no_local_blocks _ _ Own)).
Qed.
