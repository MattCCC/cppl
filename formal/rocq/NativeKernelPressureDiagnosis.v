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
From CppL Require Import NativeKernelNodeNecessity.
From CppL Require Import NativeKernelRepackNodes NativeKernelPoolShortage.
From CppL Require Import NativeKernelCanonicalNodes NativeKernelTicketPressure.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem shortage_iff : forall h events last local, scoped_run h events last local ->
  forall E, shortage E h events = None <-> exists actions, node_realization E h events actions.
Proof.
  intros * Run E. now rewrite pressure_covered,(repack_complete _ _ _ _ Run),
    (repack_space_iff _ _ _ _ Run).
Qed.

Theorem shortage_prefix : forall h events last local, scoped_run h events last local ->
  forall E k, shortage E h events = Some k ->
  forall j, j <= length events ->
  ((exists actions, node_realization E h (firstn j events) actions) <-> j < k).
Proof.
  intros * Run E k Hit j Le.
  destruct (scoped_prefix _ _ _ _ Run (firstn j events) (skipn j events)
    (eq_sym (firstn_skipn j events))) as (mid & held & Part & _).
  rewrite <- (shortage_iff _ _ _ _ Part),pressure_covered. now apply (shortage_at _ _ _ _ Hit).
Qed.

Theorem shortage_boundary : forall h events last local, scoped_run h events last local ->
  forall E k, shortage E h events = Some k ->
  (exists actions, node_realization E h (firstn (Nat.pred k) events) actions) /\
  (forall actions, ~ node_realization E h (firstn k events) actions).
Proof.
  intros * Run E k Hit.
  pose proof (alarm_positive _ _ _ Hit) as Range. split.
  - apply (proj2 (shortage_prefix _ _ _ _ Run _ _ Hit (Nat.pred k) ltac:(lia))). lia.
  - intros actions W. pose proof (proj1 (shortage_prefix _ _ _ _ Run _ _ Hit k ltac:(lia))
      (ex_intro _ actions W)). lia.
Qed.

Theorem shortage_source : forall h events last local, scoped_run h events last local ->
  forall E k, shortage E h events = Some k ->
  exists p q id b mid held,
    events = p ++ GrantBlock id b :: q /\ k = S (length p) /\
    scoped_run h p mid held /\ length held = pool_capacity E h events /\
    id = serial mid /\ room_between b (inventory mid) = true /\
    space_for E (inventory h) (length held) /\
    ~ space_for E (inventory h) (S (length held)).
Proof.
  intros * Run E k Hit.
  destruct (scoped_alarm _ _ _ _ Run _ _ Hit) as
    (p & q & id & b & mid & held & after & Split & Size & Part & _ & Full & Id & Room & _).
  exists p,q,id,b,mid,held. split;[assumption|]. split;[assumption|].
  split;[assumption|]. split;[assumption|]. split.
  - rewrite Id. symmetry. exact (serial_exact _ _ _ (proj1 (proj2 Part))).
  - split;[assumption|]. rewrite Full,!(shortage_capacity _ _ _ _ Hit). lia.
Qed.

Theorem shortage_on_append : forall h xs,
  forall E k, shortage E h xs = Some k -> forall ys, shortage E h (xs ++ ys) = Some k.
Proof.
  intros h xs E k Hit ys.
  assert (Size : pool_capacity E h (xs ++ ys) = pool_capacity E h xs).
  { apply Nat.le_antisymm.
    - apply (proj1 (shortage_capacity _ _ _ _ Hit _)). apply capacity_reached.
    - assert (Le : pool_capacity E h xs <= high_water 0 (xs ++ ys)).
      { rewrite water_append. pose proof (capacity_bound E h xs). lia. }
      apply (proj1 (capacity_exact E h (xs ++ ys) _ Le)). apply capacity_reached. }
  unfold shortage. rewrite Size. exact (alarm_before _ _ _ _ Hit ys).
Qed.
