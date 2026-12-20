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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem same_assignment_step : forall a b, ticket_action a = ticket_action b ->
  forall pool, assign_slot pool a = assign_slot pool b.
Proof.
  intros [id x|id addr] [key y|key other] Eq pool;try discriminate;
    injection Eq as <-;reflexivity.
Qed.

Theorem same_assignment : forall xs ys, same_tickets xs ys ->
  forall pool, assign_all pool xs = assign_all pool ys.
Proof.
  unfold same_tickets. induction xs as [|a xs IH]; intros [|b ys] Eq pool;
    try discriminate;[reflexivity|].
  injection Eq as AB Rest. cbn [assign_all]. rewrite (same_assignment_step _ _ AB).
  destruct (assign_slot pool b) as [[e mid]|];[now rewrite (IH _ Rest)|reflexivity].
Qed.

Theorem canonical_repack : forall xs ys, same_tickets xs ys ->
  forall E h, repack_nodes E h xs = repack_nodes E h ys.
Proof.
  intros * Shape E h. unfold repack_nodes,search_pool.
  rewrite (proj2 (same_tickets_pressure _ _ Shape 0)).
  destruct (place_nodes _ _ _);[now apply same_assignment|reflexivity].
Qed.

Theorem repack_idempotent : forall E h events actions pool,
  repack_nodes E h events = Some (actions,pool) ->
  repack_nodes E h actions = Some (actions,pool).
Proof.
  intros * Hit. destruct (repack_parts _ _ _ _ _ Hit) as (ps & Plan & Done).
  rewrite <- (canonical_repack _ _ (proj1 (assign_trace _ _ _ _ Done))). exact Hit.
Qed.

Theorem repack_exact_size : forall h events last local, scoped_run h events last local ->
  forall E actions pool, repack_nodes E h events = Some (actions,pool) ->
    length (occupied pool) = length local /\
    length (idle pool) + length local = high_water 0 events.
Proof.
  intros * Run E actions pool Hit.
  destruct (repack_parts _ _ _ _ _ Hit) as (ps & Plan & Done).
  pose proof (scoped_assignment_width _ _ _ _ Run _ _ _ Done) as Sizes.
  now rewrite length_map,(proj1 (pool_ok _ _ _ _ (proj1 Run) Plan)) in Sizes.
Qed.

Theorem repack_space_iff : forall h events last local, scoped_run h events last local ->
  forall E, (exists actions pool, repack_nodes E h events = Some (actions,pool)) <->
    space_for E (inventory h) (high_water 0 events).
Proof.
  intros * Run E. split;[|apply (repack_ready _ _ _ _ Run)].
  intros (actions & pool & Hit).
  exact (realization_space _ _ _ _ (repack_realizes _ _ _ _ Run _ _ _ Hit)).
Qed.

Theorem repack_none_iff : forall h events last local, scoped_run h events last local ->
  forall E, repack_nodes E h events = None <-> search_pool E h events = None.
Proof.
  intros * Run E. split.
  - intros No. destruct (search_pool E h events) as [ps|] eqn:Plan;[|reflexivity].
    destruct (repack_ready _ _ _ _ Run E (proj1 (pool_space _ _ _) (ex_intro _ ps Plan)))
      as (a & p & Hit). congruence.
  - unfold repack_nodes. intros No. now rewrite No.
Qed.

Theorem repack_maximum : forall h events last local, scoped_run h events last local ->
  forall E actions pool, repack_nodes E h events = Some (actions,pool) ->
  forall order, Permutation (occupied pool) order ->
    repack_nodes E h (actions ++ relinquish order) <> None.
Proof.
  intros * Run E actions pool Hit order Perm.
  destruct (repack_run _ _ _ _ Run _ _ _ Hit) as (Shape & Nodes & Check & _).
  pose proof (scoped_dispose _ _ _ _ Check order Perm) as Closed.
  assert (Typed : node_trace E (actions ++ relinquish order)).
  { rewrite node_trace_split. split;[assumption|apply node_trace_release]. }
  destruct (repack_ready _ _ _ _ Closed _ (node_peak_space _ _ _ _ Closed _ Typed))
    as (a & p & Full). congruence.
Qed.
