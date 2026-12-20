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
From CppL Require Import NativeKernelPressureDiagnosis NativeKernelOpenInventory NativeKernelPoolGrowth.
From CppL Require Import NativeKernelNodeRows.
From CppL Require Import NativeKernelSettledNodes NativeKernelRepackPrefix.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem reverse_close_water : forall E ps id n,
  high_water n (release_nodes E id ps) = n.
Proof.
  induction ps as [|p ps IH];intros;[reflexivity|].
  cbn [release_nodes]. rewrite water_append,IH.
  pose proof (water_last (release_nodes E (S id) ps) n) as H.
  rewrite IH in H. cbn [high_water adjust_load]. lia.
Qed.

Theorem cycle_water : forall E ps id, high_water 0 (node_cycle E id ps) = length ps.
Proof. unfold node_cycle. intros. rewrite water_append,open_peak,reverse_close_water,open_height. lia. Qed.

Theorem predicted_water : forall E h n t limit e count j,
  refused_copy E h n t limit e -> predict_copy E h n t = CopyStops count j e ->
  high_water 0 (refusal_events E h t count) = count.
Proof.
  intros * Refuse Price.
  destruct (proj1 (predicted_prefix _ _ _ _ _ _ _ _ Refuse Price)) as
    (paid & k & tail & _ & _ & _ & _ & Cases).
  assert (Fits : count <= clone_slots E h t) by (destruct Cases as [[? _]|[? _]];lia).
  unfold refusal_events,prefix_addresses. rewrite cycle_water,length_firstn.
  apply Nat.min_l. exact Fits.
Qed.

Theorem cleanup_water : forall tag f t how xs n,
  high_water n (xs ++ close_events tag f t how) = high_water n xs.
Proof.
  intros. destruct how;cbn [close_events];first [now rewrite app_nil_r|apply disposal_peak].
Qed.

Theorem clone_water : forall E start t ps, map (addresses (cells t) ps) (cells t) = ps ->
  forall changes,
  high_water 0 (clone_grants E start t ps ++ changes) = high_water (length ps) changes.
Proof.
  intros * Choice changes. unfold clone_grants. rewrite water_append,open_peak,open_height.
  pose proof (Permutation_length (Permutation_map (addresses (cells t) ps) (preorder_cells t))) as Size.
  rewrite Choice in Size. rewrite Size. pose proof (water_initial changes (length ps)).
  cbn [Nat.add]. lia.
Qed.

Theorem delivery_water : forall E initial ps heap reserve u tag f t steps a c b d h
    pre view how s w trace final local,
  delivery_log E initial (clone_grants E (serial initial) t ps) heap reserve u
    tag f t steps a c b d h pre view how s w trace final local ->
  map (addresses (cells t) ps) (cells t) = ps ->
  exists changes full tag' loc' last,
    table_log E (active initial) reserve u heap tag f t steps changes full tag' loc' last /\
    high_water 0 trace = high_water (length ps) changes.
Proof.
  intros * (changes & full & tag' & loc' & last & g' & Trail & _ & _ & _ & -> & _) Choice.
  exists changes,full,tag',loc',last. split;[assumption|].
  now rewrite clone_water,cleanup_water by assumption.
Qed.

Theorem copy_floor : forall E initial reserve sc env
    n f b d h u V m R D x y t s ps payload trace final local,
  copy_receipt E initial reserve sc env n f b d h u V m R D x y t s ps payload trace final local ->
  length ps <= high_water 0 trace.
Proof.
  intros * Receipt. unfold copy_receipt in Receipt.
  destruct Receipt as (heap & _ & _ & Chosen & _ & _ & Loop).
  destruct (receipt_delivery _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Loop)
    as (steps & F & pre & view & s' & w & how & _ & _ & Log & _).
  destruct (delivery_water _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Log Chosen)
    as (changes & full & tag' & loc' & last & _ & Hit).
  rewrite Hit. apply water_initial.
Qed.
