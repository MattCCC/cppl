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
From CppL Require Import NativeKernelCallerAccount.
From CppL Require Import NativeKernelAccountedEnd.
From CppL Require Import NativeKernelSubtractAccount NativeKernelTrialCharges NativeKernelRefusedTrial.
From CppL Require Import NativeKernelNestedDonor NativeKernelSubtractComparison NativeKernelImageExecution NativeKernelArgumentImage NativeKernelBorrowedWindow NativeKernelNestedCheck NativeKernelNestedReplay NativeKernelSubtractionInputs NativeKernelCallerLifetime NativeKernelExpressionExit NativeKernelTablePairRead NativeKernelProtectedGrants NativeKernelNestedProtection NativeKernelNodeCapacity NativeKernelSubtractDecision NativeKernelGuardedReplay NativeKernelDenialRecovery NativeKernelObservedLedger NativeKernelGrantSections NativeKernelOwnerTickets NativeKernelBorrowedTickets NativeKernelObservedSections NativeKernelStackOwners NativeKernelExpressionRead NativeKernelStackOperands.
From CppL Require Import NativeKernelObservationReplay NativeKernelObservedReservations NativeKernelScopedReservations NativeKernelNestedAccount NativeKernelSectionAliases NativeKernelNestedHistory NativeKernelReplayHistory.
From CppL Require Import NativeKernelWitnessedRuns.
From CppL Require Import NativeKernelWitnessedCopy NativeKernelMemoryEntry NativeKernelScannedSubtraction.
From CppL Require Import NativeKernelObservedExecution.
From CppL Require Import NativeKernelObservedAttempt NativeKernelCloneSchedule NativeKernelClockOrder NativeKernelCloneCalls NativeKernelCloneClocks NativeKernelMeasuredClone NativeKernelMeasuredCopy NativeKernelCloneLimit NativeKernelCloneSlots NativeKernelSourceRefusal NativeKernelPlannedCopy NativeKernelPredictCopy NativeKernelPredictedTermination NativeKernelPredictedRelease.
From CppL Require Import NativeKernelObservedConstructor.
From CppL Require Import NativeKernelLoopReceipt.
From CppL Require Import NativeKernelCopyReceipt.
From CppL Require Import NativeKernelSettledCall.
From CppL Require Import NativeKernelPeakLimit.
From CppL Require Import NativeKernelCopyRetries NativeKernelObservedRecovery.
From CppL Require Import NativeKernelSourcePrediction.
From CppL Require Import NativeKernelCapacityProbe.
From CppL Require Import NativeKernelCapacityMatch NativeKernelSourceTransfer.
From CppL Require Import NativeKernelServicePartition.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The unchanged service can refuse before the arena fills. Only the
   successful requests preceding its first refusal need real blocks. *)
Definition records_grants E h n t ps full :=
  length ps = allocations_before_exit E n t /\ Forall (appropriate E) ps /\
  replay_events h (grant_nodes E (serial h) ps) = Some full.

Theorem recorded_positions : forall E h n t ps full, arena_ok h ->
  records_grants E h n t ps full ->
  physical E (inventory h) ps /\
  serial full = serial h + allocations_before_exit E n t /\
  inventory full = rev (map (node_at E) ps) ++ inventory h /\
  arena_ok full.
Proof.
  intros * Ok (Size & Fit & Replay).
  pose proof (placement_from_reservations E ps h full Ok Fit Replay) as Place.
  destruct (place_reservations _ _ _ Ok Place) as (g & Grants & Shape & Count & Good & _).
  rewrite Replay in Grants. injection Grants as <-.
  split;[exact (proj1 (layout_placement _ _ _ (proj2 (proj2 Ok))) Place)|].
  rewrite Size in Count. exact (conj Count (conj Shape Good)).
Qed.

Theorem records_iff : forall E h n t, arena_ok h ->
  ((exists ps full, records_grants E h n t ps full) <->
    allocations_before_exit E n t <= clone_slots E h t).
Proof.
  intros * Ok. rewrite slots_iff by apply original_limit. split.
  - intros (ps & full & Size & Fit & Log).
    pose proof (placement_from_reservations E ps h full Ok Fit Log) as Place.
    rewrite <- Size. apply place_nodes_complete. exact (placed_capacity _ _ _ Place).
  - intros (ps & Plan). destruct (place_nodes_sound _ _ _ _ Plan) as [Size Place].
    destruct (place_reservations _ _ _ Ok Place) as (full & Log & _).
    exists ps,full. split;[exact Size|].
    exact (conj (proj2 (proj1 (layout_placement _ _ _ (proj2 (proj2 Ok))) Place)) Log).
Qed.

Theorem original_replayable : forall E h n t, arena_ok h ->
  (space_for E (inventory h) (allocations_before_exit E n t) <->
    exists ps full, records_grants E h n t ps full).
Proof.
  intros * Ok. split.
  - intros Space. apply (proj2 (records_iff E h n t Ok)).
    apply (proj2 (slots_iff E h t _ (original_limit E n t))). now apply place_nodes_complete.
  - intros (ps & full & Size & Fit & Log). rewrite <- Size.
    exact (placed_capacity _ _ _ (placement_from_reservations _ _ _ _ Ok Fit Log)).
Qed.

Theorem recorded_release : forall E h n t ps full, arena_ok h ->
  records_grants E h n t ps full ->
  scoped_run h (node_cycle E (serial h) ps) (Arena (serial full) (active h)) [].
Proof.
  intros * Ok (Size & Fit & Replay).
  pose proof (placement_from_reservations _ _ _ _ Ok Fit Replay) as Place.
  destruct (place_reservations _ _ _ Ok Place) as (g & Log & _ & _ & _ & Drop).
  rewrite Replay in Log. injection Log as <-.
  assert (Cycle : replay_events h (node_cycle E (serial h) ps) =
      Some (Arena (serial full) (active h))).
  { unfold node_cycle. rewrite replay_append,Replay. exact Drop. }
  exact (conj Ok (conj Cycle (owns_empty _ (replay_preserves _ _ _ Ok Cycle)))).
Qed.

Theorem recorded_account : forall E h n t ps full, arena_ok h ->
  records_grants E h n t ps full ->
  let events := node_cycle E (serial h) ps in
  length events = 2 * allocations_before_exit E n t /\
  issued events = seq (serial h) (allocations_before_exit E n t) /\
  Forall (retired (Arena (serial full) (active h))) (issued events).
Proof.
  intros * Ok Paid events.
  pose proof (recorded_release _ _ _ _ _ _ Ok Paid) as Scope.
  pose proof (proj1 (proj2 (recorded_positions _ _ _ _ _ _ Ok Paid))) as Count.
  destruct (scoped_retirement _ _ _ Scope) as (Size & Gone & _).
  pose proof (proj1 (proj2 Scope)) as Run.
  pose proof (serial_exact _ _ _ Run) as Clock.
  cbn [serial] in Size,Clock. split;[unfold events;lia|]. split;[|exact Gone].
  unfold events. rewrite (issued_seq _ _ _ Run). f_equal. lia.
Qed.
