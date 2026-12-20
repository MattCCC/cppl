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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Definition pool_capacity E h xs := used_nodes E (inventory h) (high_water 0 xs).
Definition shortage E h xs := alarm (pool_capacity E h xs) 0 xs.

Theorem capacity_bound : forall E h xs, pool_capacity E h xs <= high_water 0 xs.
Proof. intros. apply attempt_bound. Qed.

Theorem capacity_reached : forall E h xs,
  space_for E (inventory h) (pool_capacity E h xs).
Proof.
  intros. destruct (place_nodes_sound _ _ _ _
    (attempted_packed E (high_water 0 xs) (inventory h))) as [_ Pl].
  exact (placed_capacity _ _ _ Pl).
Qed.

Theorem capacity_refused : forall E h xs, pool_capacity E h xs < high_water 0 xs ->
  ~ space_for E (inventory h) (S (pool_capacity E h xs)).
Proof.
  intros * Short. apply (proj1 (no_room_exact _ _ _)).
  exact (failed_next E (high_water 0 xs) (inventory h) Short).
Qed.

Theorem capacity_exact : forall E h xs k, k <= high_water 0 xs ->
  (space_for E (inventory h) k <-> k <= pool_capacity E h xs).
Proof.
  intros * Le. split.
  - intros Space. destruct (le_dec k (pool_capacity E h xs));[assumption|].
    exfalso. apply (capacity_refused E h xs ltac:(lia)).
    exact (space_smaller _ _ _ Space (S (pool_capacity E h xs)) ltac:(lia)).
  - intros Small. exact (space_smaller _ _ _ (capacity_reached E h xs) k Small).
Qed.

Theorem shortage_clear : forall E h xs,
  shortage E h xs = None <-> exists ps, search_pool E h xs = Some ps.
Proof. intros. unfold shortage. rewrite alarm_clear,pool_space. symmetry. now apply capacity_exact. Qed.

Theorem shortage_reported : forall E h xs,
  search_pool E h xs = None <-> exists k, shortage E h xs = Some k.
Proof.
  intros. unfold shortage. rewrite <- alarm_excess. apply failure_at_capacity.
Qed.

Theorem prefix_room : forall E h p q,
  space_for E (inventory h) (high_water 0 p) <->
  high_water 0 p <= pool_capacity E h (p ++ q).
Proof. intros. apply capacity_exact. rewrite water_append. lia. Qed.

Theorem shortage_at : forall E h xs k, shortage E h xs = Some k ->
  forall j, j <= length xs ->
  (space_for E (inventory h) (high_water 0 (firstn j xs)) <-> j < k).
Proof.
  intros * Hit j Size.
  rewrite (prefix_room E h _ (skipn j xs)),firstn_skipn.
  rewrite <- (alarm_clear _ _ _). unfold shortage in Hit. split.
  - intros Clear.
    pose proof (alarm_after _ _ _ Clear (skipn j xs)) as Later.
    rewrite firstn_skipn,Hit in Later.
    destruct (alarm (pool_capacity E h xs) (final_load 0 (firstn j xs)) (skipn j xs)) as [t|] eqn:Step;[|discriminate].
    injection Later as Eq. rewrite length_firstn,Nat.min_l in Eq by assumption.
    destruct t;[|lia]. apply alarm_zero in Step.
    apply alarm_clear in Clear. pose proof (water_last (firstn j xs) 0). lia.
  - intros Early. destruct (alarm (pool_capacity E h xs) 0 (firstn j xs)) as [i|] eqn:A;
      [|reflexivity].
    pose proof (alarm_before _ _ _ _ A (skipn j xs)) as B.
    rewrite firstn_skipn,Hit in B. injection B as Eq.
    pose proof (proj1 (alarm_first _ _ _ _ A)) as Bound.
    rewrite length_firstn in Bound. lia.
Qed.
