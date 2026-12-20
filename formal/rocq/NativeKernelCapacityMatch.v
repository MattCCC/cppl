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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition allocations_before_exit E n t :=
  charge_of (length (cells t)) (source_prediction E n t).

Theorem original_limit : forall E n t,
  allocations_before_exit E n t <= length (cells t).
Proof.
  intros. unfold allocations_before_exit,source_prediction.
  pose proof (full_probe E (clone_schedule t (S n)) 0 (length (cells t))
    ltac:(now rewrite schedule_length)) as Full.
  destruct (probe_copy _ _ _ _);[apply Nat.le_refl|].
  destruct Full as (paid & tail & Eq & Count & _).
  pose proof (schedule_length t (S n)) as Size.
  rewrite Eq,length_app in Size. cbn [length] in Size. cbn [charge_of]. lia.
Qed.

Theorem service_before_capacity : forall E h n t,
  allocations_before_exit E n t < clone_slots E h t ->
  predict_copy E h n t = source_prediction E n t.
Proof.
  intros * Early. unfold allocations_before_exit in Early. rewrite capacity_prediction.
  unfold cap_answer. rewrite schedule_length,(proj2 (Nat.ltb_lt _ _) Early). reflexivity.
Qed.

Theorem capacity_first : forall E h n t, clone_slots E h t < length (cells t) ->
  clone_slots E h t <= allocations_before_exit E n t ->
  exists j, nth_error (clone_schedule t (S n)) (clone_slots E h t) = Some j /\
    predict_copy E h n t = CopyStops (clone_slots E h t) j AllocationFailure.
Proof.
  intros * Short Later. unfold allocations_before_exit in Later. rewrite capacity_prediction.
  unfold cap_answer. rewrite schedule_length,(proj2 (Nat.ltb_ge _ _) Later).
  assert (Exists : nth_error (clone_schedule t (S n)) (clone_slots E h t) <> None).
  { apply nth_error_Some. now rewrite schedule_length. }
  destruct (nth_error _ _) as [j|];[exists j;auto|contradiction].
Qed.

Theorem service_unbounded : forall E h n t,
  space_for E (inventory h) (length (cells t)) ->
  predict_copy E h n t = source_prediction E n t.
Proof.
  intros * Space. unfold predict_copy,source_prediction.
  pose proof (proj2 (slots_sufficient E h t) Space).
  pose proof (slots_bound E h t).
  replace (clone_slots E h t) with (length (cells t)) by lia. reflexivity.
Qed.

Theorem placed_requests : forall E h n t,
  charge_of (length (cells t)) (predict_copy E h n t) =
    Nat.min (allocations_before_exit E n t) (clone_slots E h t).
Proof.
  intros. destruct (Nat.lt_ge_cases (allocations_before_exit E n t) (clone_slots E h t))
    as [Early|Late].
  - rewrite (service_before_capacity E h n t Early),Nat.min_l by lia. reflexivity.
  - rewrite Nat.min_r by lia.
    destruct (Nat.lt_ge_cases (clone_slots E h t) (length (cells t))) as [Short|Fits].
    + destruct (capacity_first E h n t Short Late) as (j & _ & Pred).
      rewrite Pred. reflexivity.
    + rewrite (service_unbounded E h n t (proj1 (slots_sufficient E h t) Fits)).
      change (allocations_before_exit E n t = clone_slots E h t).
      pose proof (original_limit E n t). lia.
Qed.

Theorem matching_capacity : forall E h n t,
  predict_copy E h n t = source_prediction E n t ->
  space_for E (inventory h) (allocations_before_exit E n t).
Proof.
  intros * Same. pose proof (placed_requests E h n t) as Charges.
  rewrite Same in Charges. fold (allocations_before_exit E n t) in Charges.
  destruct (proj1 (slots_iff E h t _ (original_limit E n t)) ltac:(lia)) as (ps & Plan).
  destruct (place_nodes_sound _ _ _ _ Plan) as [Size Shape].
  rewrite <- Size. exact (placed_capacity _ _ _ Shape).
Qed.
