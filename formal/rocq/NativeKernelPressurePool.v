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
From CppL Require Import NativeKernelTracePressure.
From CppL Require Import NativeKernelScopedPressure.
From CppL Require Import NativeKernelPressureSegments NativeKernelPressureAlarm NativeKernelAlarmPosition.
From CppL Require Import NativeKernelScopedAlarm.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


(* A pool is a set of addresses available for interchangeable nodes.
   It does not reserve the blocks or advance the caller clock. *)
Definition search_pool E h events :=
  place_nodes E (inventory h) (high_water 0 events).

Definition enough_pool E h events ps :=
  physical E (inventory h) ps /\ high_water 0 events <= length ps.

Theorem shorter_placement : forall E ps bs, placement E bs ps ->
  forall k, k <= length ps -> placement E bs (firstn k ps).
Proof.
  induction ps as [|p ps IH]; intros bs Pl [|k] Le;try exact I.
  - destruct Pl as [First Rest]. simpl in Le. split;[assumption|].
    apply IH;[assumption|lia].
Qed.

Theorem space_smaller : forall E bs n, space_for E bs n ->
  forall k, k <= n -> space_for E bs k.
Proof.
  intros * Capacity k Le.
  destruct (place_nodes_complete _ _ _ Capacity) as (ps & Plan).
  destruct (place_nodes_sound _ _ _ _ Plan) as (Size & Pl).
  pose proof (placed_capacity _ _ _ (shorter_placement _ _ _ Pl k ltac:(lia))) as H.
  now rewrite length_firstn,Size,Nat.min_l in H by lia.
Qed.

Theorem pool_ok : forall E h events ps, arena_ok h -> search_pool E h events = Some ps ->
  length ps = high_water 0 events /\ physical E (inventory h) ps.
Proof.
  intros * OK Hit. destruct (place_nodes_sound _ _ _ _ Hit) as (Size & Pl).
  split;[assumption|]. now apply (proj1 (layout_placement _ _ _ (proj2 (proj2 OK)))).
Qed.

Theorem pool_complete : forall E h events ps, arena_ok h -> enough_pool E h events ps ->
  exists chosen, search_pool E h events = Some chosen.
Proof.
  intros * OK [Physical Le].
  pose proof (proj2 (layout_placement _ _ _ (proj2 (proj2 OK))) Physical) as Pl.
  apply place_nodes_complete. exact (space_smaller _ _ _ (placed_capacity _ _ _ Pl) _ Le).
Qed.

Theorem pool_space : forall E h events,
  (exists ps, search_pool E h events = Some ps) <->
  space_for E (inventory h) (high_water 0 events).
Proof.
  intros. split;[|apply place_nodes_complete].
  intros (ps & Hit). destruct (place_nodes_sound _ _ _ _ Hit) as (Size & Pl).
  rewrite <- Size. exact (placed_capacity _ _ _ Pl).
Qed.

Theorem pool_minimal : forall E h events last local, scoped_run h events last local ->
  forall ps, search_pool E h events = Some ps ->
  peak_limit h events (length ps) /\ forall k, peak_limit h events k -> length ps <= k.
Proof.
  intros * Run ps Hit. rewrite (proj1 (pool_ok _ _ _ _ (proj1 Run) Hit)).
  split;[exact (peak_sound _ _ _ _ Run)|]. intros k. exact (proj1 (peak_exact _ _ _ _ Run k)).
Qed.

Theorem pool_failure : forall E h events, arena_ok h ->
  (search_pool E h events = None <-> ~ exists ps, enough_pool E h events ps).
Proof.
  intros * OK. split.
  - intros No (ps & Good). destruct (pool_complete _ _ _ _ OK Good) as (? & Hit). congruence.
  - intros No. destruct (search_pool E h events) as [ps|] eqn:Hit;[|reflexivity].
    destruct (pool_ok _ _ _ _ OK Hit) as (Size & Fit).
    exfalso. apply No. exists ps. split;[assumption|lia].
Qed.

Theorem pool_reservable : forall E h events ps, arena_ok h ->
  search_pool E h events = Some ps ->
  exists full, replay_events h (grant_nodes E (serial h) ps) = Some full /\
    arena_ok full /\ serial full = serial h + high_water 0 events /\
    replay_events full (release_nodes E (serial h) ps) =
      Some (Arena (serial full) (active h)).
Proof.
  intros * OK Hit. destruct (place_nodes_sound _ _ _ _ Hit) as (Size & Pl).
  destruct (place_reservations E ps h OK Pl) as (full & Replay & _ & Clock & Safe & Back).
  exists full. rewrite <- Size. auto.
Qed.
