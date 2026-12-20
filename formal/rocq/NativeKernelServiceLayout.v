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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma node_refusal_kind : forall E j e, serves_node E j = Some e -> e = AllocationFailure.
Proof.
  intros * Issue. cbn [serves_node serve demand_of bytes] in Issue.
  rewrite (proj2 (Z.ltb_ge _ _) (object_bounded E (RClass s_node))) in Issue.
  destruct (refuses E _ _ _) in Issue;[now injection Issue|discriminate].
Qed.

Theorem first_source_refusal : forall E n t count j e,
  source_prediction E n t = CopyStops count j e ->
  nth_error (clone_schedule t (S n)) count = Some j /\ serves_node E j = Some e /\
  e = AllocationFailure /\ count < length (cells t) /\
  Forall (approves E) (firstn count (clone_schedule t (S n))).
Proof.
  intros * Refused.
  pose proof (full_probe E (clone_schedule t (S n)) 0 (length (cells t))
    ltac:(now rewrite schedule_length)) as Full.
  unfold source_prediction in Refused. rewrite Refused in Full.
  destruct Full as (paid & tail & Eq & Count & Good & Denied).
  cbn [Nat.add] in Count. subst count.
  pose proof (schedule_length t (S n)) as Size.
  rewrite Eq,length_app in Size. cbn [length] in Size.
  rewrite Eq. split.
  - rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - split;[exact Denied|]. split;[exact (node_refusal_kind _ _ _ Denied)|]. split;[lia|].
    rewrite firstn_app,firstn_all,Nat.sub_diag. cbn [firstn]. now rewrite app_nil_r.
Qed.

Theorem service_exact_limit : forall E h n t,
  allocations_before_exit E n t = clone_slots E h t -> same_decision E h n t.
Proof.
  intros * Size. apply service_partition. unfold allocations_before_exit in Size.
  destruct (source_prediction E n t) as [|count j e] eqn:Source.
  - left. apply slots_sufficient. cbn [charge_of] in Size. lia.
  - right. right. cbn [charge_of] in Size.
    destruct (first_source_refusal _ _ _ _ _ _ Source) as (Tick & _ & Kind & _).
    exists j. subst e. now rewrite <- Size.
Qed.

Theorem service_charge_iff : forall E h n t,
  same_decision E h n t <-> allocations_before_exit E n t <= clone_slots E h t.
Proof.
  intros. split.
  - intros Same. apply (proj2 (slots_iff _ _ _ _ (original_limit E n t))).
    apply place_nodes_complete. exact (matching_capacity E h n t Same).
  - intros Bound. destruct (Nat.eq_dec (allocations_before_exit E n t) (clone_slots E h t)).
    + now apply service_exact_limit.
    + exact (service_before_capacity E h n t ltac:(lia)).
Qed.

Theorem service_layout_iff : forall E h n t, arena_ok h ->
  (same_decision E h n t <-> exists ps full, records_grants E h n t ps full).
Proof. intros * Ok. rewrite (records_iff _ _ _ _ Ok). apply service_charge_iff. Qed.

Theorem service_overflow_iff : forall E h n t,
  ~ same_decision E h n t <-> clone_slots E h t < allocations_before_exit E n t.
Proof. intros. rewrite service_charge_iff. lia. Qed.

Theorem fewer_grants_iff : forall E h n t,
  ~ same_decision E h n t <->
  charge_of (length (cells t)) (predict_copy E h n t) < allocations_before_exit E n t.
Proof. intros. rewrite service_overflow_iff,placed_requests. lia. Qed.
