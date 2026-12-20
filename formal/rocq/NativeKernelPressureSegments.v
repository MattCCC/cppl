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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem open_height : forall E ps id n,
  final_load n (grant_nodes E id ps) = n + length ps.
Proof.
  induction ps as [|p ps IH];intros;[simpl;lia|].
  cbn [grant_nodes final_load adjust_load]. rewrite IH. simpl. lia.
Qed.

Theorem open_peak : forall E ps id n, high_water n (grant_nodes E id ps) = n + length ps.
Proof.
  induction ps as [|p ps IH];intros;[simpl;lia|].
  cbn [grant_nodes high_water adjust_load]. rewrite IH. simpl. lia.
Qed.

Theorem close_height : forall order n, final_load n (relinquish order) = n - length order.
Proof.
  induction order as [|[id b] order IH];intros;[simpl;lia|].
  change (final_load (Nat.pred n) (relinquish order) = n - S (length order)). rewrite IH. simpl. lia.
Qed.

Theorem close_peak : forall order n, high_water n (relinquish order) = n.
Proof.
  induction order as [|[id b] order IH];intros;[reflexivity|].
  change (Nat.max n (high_water (Nat.pred n) (relinquish order)) = n). rewrite IH. lia.
Qed.

Theorem disposal_peak : forall events order n,
  high_water n (events ++ relinquish order) = high_water n events.
Proof.
  intros. rewrite water_append,close_peak. pose proof (water_last events n). lia.
Qed.

Theorem booked_peak : forall E ps id events order,
  high_water 0 (grant_nodes E id ps ++ events ++ relinquish order) =
  high_water (length ps) events.
Proof.
  intros. rewrite water_append,open_peak,open_height,disposal_peak.
  cbn [Nat.add]. pose proof (water_initial events (length ps)). lia.
Qed.

Theorem release_peak_exact : forall h events last local, scoped_run h events last local ->
  forall order, Permutation local order -> forall limit,
  peak_limit h (events ++ relinquish order) limit <-> peak_limit h events limit.
Proof.
  intros * Run order Perm limit.
  rewrite (peak_exact _ _ _ _ (scoped_dispose _ _ _ _ Run order Perm)),disposal_peak.
  symmetry. exact (peak_exact _ _ _ _ Run limit).
Qed.

Theorem closed_load : forall h events last, scoped_run h events last [] ->
  final_load 0 events = 0.
Proof. intros * Run. exact (scoped_load _ _ _ _ Run). Qed.

Theorem settled_peak_append : forall h events last, scoped_run h events last [] ->
  forall next_events, high_water 0 (events ++ next_events) =
    Nat.max (high_water 0 events) (high_water 0 next_events).
Proof. intros * Run more. now rewrite water_append,(closed_load _ _ _ Run). Qed.

Theorem settled_peak_limit : forall h events mid, scoped_run h events mid [] ->
  forall more last, scoped_run mid more last [] -> forall limit,
    peak_limit h (events ++ more) limit <->
    peak_limit h events limit /\ peak_limit mid more limit.
Proof.
  intros * A more last B limit.
  rewrite (peak_exact _ _ _ _ (closed_append _ _ _ _ _ A B)),
    (settled_peak_append _ _ _ A),(peak_exact _ _ _ _ A),(peak_exact _ _ _ _ B).
  lia.
Qed.
