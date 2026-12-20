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
From CppL Require Import NativeKernelScopedRecovery.
From CppL Require Import NativeKernelDeliveryLedger.
From CppL Require Import NativeKernelDeliveryBounds NativeKernelPlacedSubtract.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The caller may dispose of a returned table in any order. If no
   table escapes, the call itself must restore the original inventory. *)
Definition caller_account E low under owners log ids data im extra initial trace final local :=
  scoped_run initial trace final local /\
  audit_events (log ++ trace) = Some final /\
  (forall prefix suffix, trace = prefix ++ suffix ->
    exists more, recorded_image E low under owners (log ++ prefix) ids data = Some (im,more)) /\
  (forall order, Permutation local order ->
    let all := trace ++ relinquish order in
    let clean := Arena (serial final) (active initial) in
    scoped_run initial all clean [] /\
    recorded_image E low under owners (log ++ all) ids data = Some (im,extra) /\
    length all = 2 * (serial final - serial initial) /\
    Forall (retired clean) (issued all)) /\
  (local = [] -> recorded_image E low under owners (log ++ trace) ids data = Some (im,extra)).

Theorem account_run : forall E low under owners log ids data im extra initial trace final local,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some initial -> scoped_run initial trace final local ->
  caller_account E low under owners log ids data im extra initial trace final local.
Proof.
  intros * Image Log Run.
  destruct (scoped_image _ _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run) as [End [During Dispose]].
  split;[exact Run|]. split;[exact End|]. split;[exact During|]. split.
  - intros order P all clean. pose proof (scoped_dispose _ _ _ _ Run order P) as Closed.
    destruct (scoped_retirement _ _ _ Closed) as [Cost [Gone _]].
    exact (conj Closed (conj (Dispose order P) (conj Cost Gone))).
  - intros ->. exact (scoped_recovery _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run).
Qed.

Theorem account_retry : forall E low under owners log ids data im extra initial trace final local,
  caller_account E low under owners log ids data im extra initial trace final local ->
  forall order, Permutation local order ->
    let all := trace ++ relinquish order in
    let clean := Arena (serial final) (active initial) in
    audit_events (log ++ all) = Some clean /\
    recorded_image E low under owners (log ++ all) ids data = Some (im,extra) /\
    (forall later next, replay_events clean later = Some next ->
      forall id, In id (issued all) ->
        (forall addr, arena_step next (DropBlock id addr) = None) /\
        (forall fresh, In fresh (issued later) -> id < fresh)).
Proof.
  intros * [Run [End [_ [Dispose _]]]] order P all clean.
  destruct (Dispose order P) as [Closed [Image _]].
  split.
  - unfold audit_events in *. unfold all. rewrite app_assoc,replay_append,End.
    exact (release_all _ _ _ (proj2 (proj2 Run)) _ P).
  - split;[exact Image|]. intros later next Future id Old.
    destruct (scoped_retirement _ _ _ Closed) as [_ [_ Stale]].
    split;[exact (Stale id Old later next Future)|].
    intros fresh New. exact (issued_separate _ _ _ _ _ (proj1 (proj2 Closed)) Future _ _ Old New).
Qed.

Theorem account_refusal : forall E low under owners log ids data im extra heap n,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some heap -> clone_exhausted E heap n ->
  exists ps full,
    let trace := grant_nodes E (serial heap) ps ++ release_nodes E (serial heap) ps in
    let clean := Arena (serial full) (active heap) in
    length ps < n /\ ~ space_for E (inventory heap) (S (length ps)) /\
    replay_events heap (grant_nodes E (serial heap) ps) = Some full /\
    serial full = serial heap + length ps /\
    length trace = 2 * length ps /\
    caller_account E low under owners log ids data im extra heap trace clean [].
Proof.
  intros * Image Log [_ (ps & full & Size & Grant & Clock & Release & Maximal)].
  exists ps,full. cbn zeta.
  pose proof (audited_arena _ _ Log) as Ok.
  assert (Run : replay_events heap (grant_nodes E (serial heap) ps ++ release_nodes E (serial heap) ps)
    = Some (Arena (serial full) (active heap))).
  { rewrite replay_append,Grant. exact Release. }
  split;[exact Size|]. split;[exact Maximal|]. split;[exact Grant|]. split;[exact Clock|].
  split.
  - pose proof (return_count _ _ _ Run eq_refl) as Cost. cbn [serial] in Cost. lia.
  - exact (account_run _ _ _ _ _ _ _ _ _ _ _ _ _ Image Log
      (conj Ok (conj Run (owns_empty _ (replay_preserves _ _ _ Ok Run))))).
Qed.
