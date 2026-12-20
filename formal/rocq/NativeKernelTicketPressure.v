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
From CppL Require Import NativeKernelPressurePool NativeKernelOwnerStorage NativeKernelImageClearance NativeKernelIdleSlots NativeKernelTicketShape NativeKernelSlotAssignment NativeKernelTicketRemoval NativeKernelPoolExecution NativeKernelPoolFeasibility.
From CppL Require Import NativeKernelScopedAssignment.
From CppL Require Import NativeKernelNodeTrace.
From CppL Require Import NativeKernelNodeNecessity NativeKernelPoolShortage.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem same_tickets_alarm : forall xs ys, same_tickets xs ys ->
  forall limit n, alarm limit n xs = alarm limit n ys.
Proof.
  unfold same_tickets. induction xs as [|a xs IH]; intros [|b ys] Eq limit n;
    try discriminate;[reflexivity|].
  injection Eq as AB Rest. cbn [alarm].
  rewrite (same_action_load _ _ AB),(IH _ Rest). reflexivity.
Qed.

Theorem capacity_invariant : forall xs ys, same_tickets xs ys -> forall E h,
  pool_capacity E h xs = pool_capacity E h ys.
Proof.
  intros * Shape E h. unfold pool_capacity. now rewrite (proj2 (same_tickets_pressure _ _ Shape 0)).
Qed.

Theorem shortage_invariant : forall xs ys, same_tickets xs ys -> forall E h,
  shortage E h xs = shortage E h ys.
Proof.
  intros * Shape E h. unfold shortage.
  rewrite (capacity_invariant _ _ Shape). exact (same_tickets_alarm _ _ Shape _ _).
Qed.

Theorem search_invariant : forall xs ys, same_tickets xs ys -> forall E h,
  search_pool E h xs = search_pool E h ys.
Proof.
  intros * Shape E h. unfold search_pool. now rewrite (proj2 (same_tickets_pressure _ _ Shape 0)).
Qed.

Theorem search_dispose : forall E h xs order,
  search_pool E h (xs ++ relinquish order) = search_pool E h xs.
Proof. unfold search_pool. intros. now rewrite disposal_peak. Qed.

Theorem shortage_dispose : forall E h xs order,
  shortage E h (xs ++ relinquish order) = shortage E h xs.
Proof. intros. unfold shortage,pool_capacity. now rewrite disposal_peak,disposal_alarm. Qed.

Theorem pressure_covered : forall E h xs, shortage E h xs = None <->
  space_for E (inventory h) (high_water 0 xs).
Proof. intros. now rewrite shortage_clear,pool_space. Qed.

Theorem shortage_capacity : forall E h xs k, shortage E h xs = Some k ->
  forall n, space_for E (inventory h) n <-> n <= pool_capacity E h xs.
Proof.
  intros * Hit n. assert (Under : pool_capacity E h xs < high_water 0 xs).
  { apply (proj2 (alarm_excess _ _ _)). now exists k. }
  split.
  - intros Space. destruct (le_dec n (pool_capacity E h xs));[assumption|].
    exfalso. apply (capacity_refused _ _ _ Under).
    exact (space_smaller _ _ _ Space (S (pool_capacity E h xs)) ltac:(lia)).
  - intros Small. exact (space_smaller _ _ _ (capacity_reached E h xs) _ Small).
Qed.

Theorem shortage_maximal : forall E h xs k, arena_ok h -> shortage E h xs = Some k ->
  ~ exists ps full, length ps = S (pool_capacity E h xs) /\ Forall (appropriate E) ps /\
    replay_events h (grant_nodes E (serial h) ps) = Some full.
Proof.
  intros * OK Hit. apply (capacity_is_maximal E (high_water 0 xs) h OK).
  apply (proj2 (alarm_excess _ _ _)). now exists k.
Qed.
