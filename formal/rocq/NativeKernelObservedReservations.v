From Stdlib Require Import List Arith Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelLinearState NativeKernelLinear NativeKernelOrderedTable
  NativeKernelOrderedTableCopy NativeKernelCallerLifetime NativeKernelMemoryEntry
  NativeKernelImageStorage NativeKernelImageNodes NativeKernelSubtractCopy
  NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelNodeCapacity
  NativeKernelExpressionRead NativeKernelExpressionExit NativeKernelExpressionScan
  NativeKernelScannedSubtraction NativeKernelImageExecution NativeKernelPlacedSubtract
  NativeKernelTablePairRead NativeKernelSubtractionInputs NativeKernelStackOwners
  NativeKernelStackOperands NativeKernelArgumentImage NativeKernelBorrowedWindow
  NativeKernelNestedDonor NativeCxxOperands NativeKernelNestedCheck.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState
  NativeKernelAllocationLog NativeKernelAllocationImage NativeKernelAllocationPacking
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelNodeRetry.
From CppL Require Import NativeKernelTableRead NativeKernelTreeRead NativeKernelOrderedTableHistory NativeKernelMemoryImage.
From CppL Require Import NativeKernelObservedLedger NativeKernelExpressionImage NativeKernelGrantOwnership NativeKernelCellTickets.
From CppL Require Import NativeKernelGrantSections.
From CppL Require Import NativeKernelOwnerTickets NativeKernelOrderedTableSteps.
From CppL Require Import NativeKernelBorrowedTickets NativeKernelImageSlices NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelObservedSections NativeKernelAllocationSnapshot.
From CppL Require Import NativeKernelScopedRecovery NativeKernelScopedReservations NativeKernelEventCosts NativeKernelGrantUnwind NativeKernelCallerAccount NativeKernelIssuedGrants NativeKernelSelectionFrame.
From CppL Require Import NativeKernelObservationReplay.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem observation_reserved : forall E low under args log ids data V m p q M n a b im extra decoded,
  observe_pair E low under args log ids data V m p q M n a b = Some (im,extra,decoded) ->
  forall h trace final local k, audit_events log = Some h ->
  scoped_run h trace final local -> m <= k ->
  exists newer, active final = newer ++ active h /\ Permutation local newer /\
    observe_pair E low under args (log ++ trace) ids data V k p q M n a b =
      Some (im,newer ++ extra,decoded).
Proof.
  intros * Scan h trace final local k Log Run Time.
  pose proof (observation_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan k Time) as Next.
  apply observation_exact in Next as [Image Check].
  destruct (reservations_order _ _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run)
    as (newer & State & P & End).
  exists newer. split;[exact State|]. split;[exact P|].
  apply observation_exact. exact (conj End Check).
Qed.

Theorem observation_no_leak : forall E low under args log ids data V m p q M n a b im extra decoded,
  observe_pair E low under args log ids data V m p q M n a b = Some (im,extra,decoded) ->
  forall h trace final local k, audit_events log = Some h ->
  scoped_run h trace final local -> m <= k ->
  (observe_pair E low under args (log ++ trace) ids data V k p q M n a b =
    Some (im,extra,decoded) <-> local = []).
Proof.
  intros * Scan h trace final local k Log Run Time.
  pose proof (observation_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan k Time) as Next.
  apply observation_exact in Next as [Image Check].
  rewrite observation_exact,(reservations_equal _ _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run). tauto.
Qed.

Theorem observation_inside : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall heap trace final local, audit_events log = Some heap ->
  scoped_run heap trace final local ->
  forall prefix suffix k, trace = prefix ++ suffix -> m <= k ->
  exists mid newer,
    audit_events (log ++ prefix) = Some mid /\
    active mid = newer ++ active heap /\
    observe_pair E low under args (log ++ prefix) ids data V k p q M n a b =
      Some (im,newer ++ extra,(((R,x),l),((D,y),r),(t,u))) /\
    table_snapshot mid ids im (newer ++ extra) l R t /\
    table_snapshot mid ids im (newer ++ extra) r D u /\
    length newer <= serial final - serial heap.
Proof.
  intros * Scan heap trace final local Log Run prefix suffix k Cut Time.
  destruct (scoped_prefix _ _ _ _ Run _ _ Cut) as (mid & held & Part & Clocks & Limit).
  destruct (observation_reserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan
    _ _ _ _ _ Log Part Time) as (newer & State & P & Next).
  assert (Before : audit_events (log ++ prefix) = Some mid).
  { unfold audit_events in *. rewrite replay_append,Log. exact (proj1 (proj2 Part)). }
  destruct (observed_snapshots E low under args (log ++ prefix) ids data V k p q M n a b im
    (newer ++ extra) R x l D y r t u Next _ Before) as [Left Right].
  exists mid,newer. rewrite <- (Permutation_length P).
  exact (conj Before (conj State (conj Next (conj Left (conj Right Limit))))).
Qed.

Theorem observation_dispose : forall E low under args log ids data V m p q M n a b im extra decoded,
  observe_pair E low under args log ids data V m p q M n a b = Some (im,extra,decoded) ->
  forall h trace final local, audit_events log = Some h -> scoped_run h trace final local ->
  forall order k, Permutation local order -> m <= k ->
    let all := trace ++ relinquish order in
    audit_events (log ++ all) = Some (Arena (serial final) (active h)) /\
    observe_pair E low under args (log ++ all) ids data V k p q M n a b = Some (im,extra,decoded) /\
    Forall (retired (Arena (serial final) (active h))) (issued all).
Proof.
  intros * Scan h trace final local Log Run order k P Time all.
  pose proof (scoped_dispose _ _ _ _ Run order P) as Closed.
  split.
  - unfold audit_events in *. rewrite replay_append,Log. exact (proj1 (proj2 Closed)).
  - split;[|exact (proj1 (proj2 (scoped_retirement _ _ _ Closed)))].
    exact (proj2 (observation_no_leak _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan
      _ _ _ _ _ Log Closed Time) eq_refl).
Qed.
