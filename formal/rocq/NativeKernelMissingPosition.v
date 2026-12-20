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
From CppL Require Import NativeKernelServicePartition.
From CppL Require Import NativeKernelOriginalGrants.
From CppL Require Import NativeKernelServiceLayout.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma granted_before : forall E ticks k, Forall (approves E) (firstn k ticks) ->
  forall i j, i < k -> nth_error ticks i = Some j -> serves_node E j = None.
Proof.
  intros E ticks. induction ticks as [|x ticks IH];intros [|k] Paid [|i] j Less At;
    try discriminate;try lia.
  - injection At as <-. exact (proj1 (proj1 (Forall_cons_iff _ _ _) Paid)).
  - exact (IH k (proj2 (proj1 (Forall_cons_iff _ _ _) Paid)) i j ltac:(lia) At).
Qed.

Theorem successful_clocks : forall E n t,
  Forall (approves E) (firstn (allocations_before_exit E n t) (clone_schedule t (S n))).
Proof.
  intros. unfold allocations_before_exit.
  destruct (source_prediction E n t) as [|k j e] eqn:Decision.
  - apply approvals_prefix. exact (proj1 (source_ready E n t) Decision).
  - destruct (first_source_refusal _ _ _ _ _ _ Decision) as (_ & _ & _ & _ & Good).
    exact Good.
Qed.

Theorem missing_position : forall E h n t, ~ same_decision E h n t ->
  exists j, nth_error (clone_schedule t (S n)) (clone_slots E h t) = Some j /\
    serves_node E j = None /\ serves_node (copy_service E h n t) j = Some AllocationFailure /\
    predict_copy E h n t = CopyStops (clone_slots E h t) j AllocationFailure /\
    (forall i k, i < clone_slots E h t -> nth_error (clone_schedule t (S n)) i = Some k ->
      serves_node E k = None /\ serves_node (copy_service E h n t) k = None).
Proof.
  intros * Changed.
  pose proof (proj1 (service_overflow_iff E h n t) Changed) as More.
  destruct (planned_only _ _ _ _ Changed) as (_ & _ & j & At & Stop & _).
  pose proof (granted_before _ _ _ (successful_clocks E n t)) as Paid.
  exists j. split;[exact At|]. split;[exact (Paid _ _ More At)|].
  split;[exact (service_at_limit E _ _ _ At)|]. split;[exact Stop|].
  intros i k Earlier Tick. unfold copy_service.
  rewrite (previous_service E _ _ _ _ _ Earlier Tick).
  split;exact (Paid i k ltac:(lia) Tick).
Qed.

Theorem unrepresentable_grant : forall E h n t, arena_ok h -> ~ same_decision E h n t ->
  let k := clone_slots E h t in
  (exists ps full, length ps = k /\ physical E (inventory h) ps /\
    replay_events h (grant_nodes E (serial h) ps) = Some full /\
    forall p, room_for E (inventory full) p <> true) /\
  ~ exists ps full, length ps = S k /\ Forall (appropriate E) ps /\
    replay_events h (grant_nodes E (serial h) ps) = Some full.
Proof.
  intros * Ok Changed k.
  pose proof (proj1 (service_overflow_iff E h n t) Changed) as More.
  assert (Short : clone_slots E h t < length (cells t)) by
    (pose proof (original_limit E n t);lia).
  split;[|exact (slots_full E h t Ok Short)].
  destruct (slot_layout E h t Ok k (le_n _)) as (Length & Safe & full & Grants & Clock & _).
  exists (prefix_addresses E h t k),full.
  split;[exact Length|]. split;[exact Safe|]. split;[exact Grants|].
  exact (no_extra_slot E h t (prefix_addresses E h t k) full Ok Length Short Safe Grants
    ltac:(unfold prefix_addresses;rewrite Length;exact Clock)).
Qed.
