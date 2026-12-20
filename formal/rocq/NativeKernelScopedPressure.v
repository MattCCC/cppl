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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem owner_width : forall h base local, owns_prefix h base local ->
  length (active h) = length local + length base.
Proof.
  intros * Own. pose proof (Permutation_length (owns_inventory _ _ _ Own)) as Size.
  now rewrite length_app in Size.
Qed.

Theorem scoped_balance : forall h events last local, scoped_run h events last local ->
  length local + length events = 2 * grant_count events.
Proof.
  intros * Run. pose proof (proj1 (scoped_cost _ _ _ _ Run)) as H.
  destruct Run as [_ [Replay _]]. rewrite (serial_exact _ _ _ Replay) in H. lia.
Qed.

Theorem scoped_funded : forall h events last local,
  scoped_run h events last local -> funded 0 events.
Proof.
  intros * Run p q Split.
  destruct (scoped_prefix _ _ _ _ Run p q Split) as (mid & held & Part & _).
  pose proof (scoped_balance _ _ _ _ Part). lia.
Qed.

Theorem scoped_load : forall h events last local, scoped_run h events last local ->
  final_load 0 events = length local.
Proof.
  intros * Run.
  pose proof (funded_balance _ _ (scoped_funded _ _ _ _ Run)).
  pose proof (scoped_balance _ _ _ _ Run). lia.
Qed.

Theorem scoped_width : forall h events last local, scoped_run h events last local ->
  length (active last) = final_load 0 events + length (active h).
Proof.
  intros * Run. rewrite (scoped_load _ _ _ _ Run).
  exact (owner_width _ _ _ (proj2 (proj2 Run))).
Qed.

Theorem peak_achieved : forall h events last local, scoped_run h events last local ->
  exists p q mid held, events = p ++ q /\ scoped_run h p mid held /\
    length held = high_water 0 events.
Proof.
  intros * Run. destruct (water_reached events 0) as (p & q & Split & Hit).
  destruct (scoped_prefix _ _ _ _ Run p q Split) as (mid & held & Part & _).
  exists p,q,mid,held. rewrite <- (scoped_load _ _ _ _ Part). auto.
Qed.

Theorem peak_sound : forall h events last local, scoped_run h events last local ->
  peak_limit h events (high_water 0 events).
Proof.
  intros * Run p q Split.
  destruct (scoped_prefix _ _ _ _ Run p q Split) as (mid & held & Part & _).
  exists mid,held. rewrite <- (scoped_load _ _ _ _ Part),Split.
  exact (conj (proj1 (proj2 Part)) (conj (proj2 (proj2 Part)) (water_cut p q 0))).
Qed.

Theorem peak_necessary : forall h events limit, arena_ok h -> peak_limit h events limit ->
  high_water 0 events <= limit.
Proof.
  intros * Ok Bound. destruct (water_reached events 0) as (p & q & Split & Hit).
  destruct (Bound p q Split) as (mid & held & Replay & Own & Small).
  now rewrite <- Hit,(scoped_load h p mid held (conj Ok (conj Replay Own))).
Qed.

Theorem peak_exact : forall h events last local, scoped_run h events last local ->
  forall limit, peak_limit h events limit <-> high_water 0 events <= limit.
Proof.
  intros * Run limit. split.
  - apply peak_necessary. exact (proj1 Run).
  - intros Small p q Split.
    destruct (peak_sound _ _ _ _ Run p q Split) as (mid & held & Replay & Own & Le).
    exists mid,held. split;[assumption|]. split;[assumption|lia].
Qed.
