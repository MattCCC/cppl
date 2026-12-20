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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition same_decision E h n t :=
  predict_copy E h n t = source_prediction E n t.

Definition allocation_boundary E h n t :=
  exists j, nth_error (clone_schedule t (S n)) (clone_slots E h t) = Some j /\
    source_prediction E n t = CopyStops (clone_slots E h t) j AllocationFailure.

Theorem capacity_tie : forall E h n t,
  clone_slots E h t < length (cells t) ->
  clone_slots E h t <= allocations_before_exit E n t ->
  (same_decision E h n t <-> allocation_boundary E h n t).
Proof.
  intros * Short Later. destruct (capacity_first E h n t Short Later) as (j & Tick & Limit).
  unfold same_decision,allocation_boundary. rewrite Limit. split.
  - intros Same. exists j. exact (conj Tick (eq_sym Same)).
  - intros (k & At & Original). rewrite Tick in At. injection At as <-. exact (eq_sym Original).
Qed.

Theorem service_partition : forall E h n t,
  same_decision E h n t <->
  space_for E (inventory h) (length (cells t)) \/
  allocations_before_exit E n t < clone_slots E h t \/ allocation_boundary E h n t.
Proof.
  intros. split.
  - intros Same.
    destruct (Nat.lt_ge_cases (clone_slots E h t) (length (cells t))) as [Short|Space].
    + right. destruct (Nat.lt_ge_cases (allocations_before_exit E n t) (clone_slots E h t))
        as [Early|Late];[now left|right].
      exact (proj1 (capacity_tie E h n t Short Late) Same).
    + left. exact (proj1 (slots_sufficient E h t) Space).
  - intros [Space|[Early|Tie]].
    + exact (service_unbounded _ _ _ _ Space).
    + exact (service_before_capacity _ _ _ _ Early).
    + destruct Tie as (j & Tick & Source).
      assert (Short : clone_slots E h t < length (cells t)).
      { rewrite <- (schedule_length t (S n)). apply nth_error_Some. now rewrite Tick. }
      assert (Late : clone_slots E h t <= allocations_before_exit E n t).
      { unfold allocations_before_exit. rewrite Source. apply Nat.le_refl. }
      apply (proj2 (capacity_tie E h n t Short Late)). now exists j.
Qed.

Theorem planned_only : forall E h n t, ~ same_decision E h n t ->
  ~ space_for E (inventory h) (length (cells t)) /\
  clone_slots E h t <= allocations_before_exit E n t /\
  exists j, nth_error (clone_schedule t (S n)) (clone_slots E h t) = Some j /\
    predict_copy E h n t = CopyStops (clone_slots E h t) j AllocationFailure /\
    source_prediction E n t <> CopyStops (clone_slots E h t) j AllocationFailure.
Proof.
  intros * Changed.
  assert (Short : ~ space_for E (inventory h) (length (cells t))).
  { intros Space. exact (Changed (service_unbounded E h n t Space)). }
  assert (Less : clone_slots E h t < length (cells t)).
  { rewrite <- slots_sufficient in Short. lia. }
  assert (Late : clone_slots E h t <= allocations_before_exit E n t).
  { destruct (Nat.lt_ge_cases (allocations_before_exit E n t) (clone_slots E h t)) as [Early|Ok].
    - exfalso. exact (Changed (service_before_capacity E h n t Early)).
    - exact Ok. }
  split;[exact Short|]. split;[exact Late|].
  destruct (capacity_first E h n t Less Late) as (j & Tick & Refuse).
  exists j. split;[exact Tick|]. split;[exact Refuse|].
  intros Same. exact (Changed (eq_trans Refuse (eq_sym Same))).
Qed.

Theorem earlier_refusal : forall E h n t k j e,
  source_prediction E n t = CopyStops k j e -> k < clone_slots E h t ->
  predict_copy E h n t = CopyStops k j e.
Proof.
  intros * Original Early. rewrite <- Original. apply service_before_capacity.
  unfold allocations_before_exit. now rewrite Original.
Qed.

Theorem exceptional_transfer : forall E h M n a t R,
  arena_ok h -> retry_source M a t R n -> same_decision E h n t ->
  forall e, (exists d s, planned_local E h n t a d (State M n) = Some (Raised s e)) <->
    exists d s, copy_local E a d (State M n) = Some (Raised s e).
Proof.
  intros * Ok Valid Same e.
  rewrite <- (source_raises_iff E M n a t R Valid e).
  destruct Valid as (Tree & Bound & Rows & Fit).
  rewrite <- (predict_raise_iff E h M n a t R Ok Tree Bound Rows Fit e).
  unfold same_decision in Same. now rewrite Same.
Qed.
