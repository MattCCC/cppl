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

Theorem source_refusal_details : forall E M n a t R, retry_source M a t R n ->
  forall d s e, copy_local E a d (State M n) = Some (Raised s e) ->
  memory s = M /\ e = AllocationFailure /\ retry_source M a t R (next s) /\
  let count := allocations_before_exit E n t in
  count < length R /\ exists j, source_prediction E n t = CopyStops count j e /\
    nth_error (clone_schedule t (S n)) count = Some j /\ S n < j < next s /\
    serves_node E j = Some e.
Proof.
  intros * Table d s e Run.
  destruct (source_at_depth E M n a t R Table d (Raised s e) Run)
    as (Memory & Stop & k & j & Source & Hit & Size & Clock & Refuse).
  split;[exact Memory|]. split;[exact (node_refusal_kind _ _ _ Refuse)|]. split.
  - destruct Table as (Tree & Bound & Rows & Fit).
    exact (conj Tree (conj (below_later n (next s) M Bound ltac:(lia)) (conj Rows Fit))).
  - assert (Count : allocations_before_exit E n t = k).
    { unfold allocations_before_exit. now rewrite Source. }
    cbv zeta. rewrite Count. split;[exact Size|]. exists j.
    exact (conj Source (conj Hit (conj Clock Refuse))).
Qed.

Theorem faithful_failure : forall E h M n a t R, arena_ok h -> retry_source M a t R n ->
  forall d s e, copy_local E a d (State M n) = Some (Raised s e) ->
  (exists ps full, records_grants E h n t ps full) ->
  exists fuel other j count,
    planned_local E h n t a fuel (State M n) = Some (Raised other e) /\
    memory s = M /\ memory other = M /\
    source_prediction E n t = CopyStops count j e /\ predict_copy E h n t = CopyStops count j e /\
    count < length R /\ S n < j /\ j < next s /\ j < next other /\
    scoped_run h (refusal_events E h t count) (after_refusal h count) [].
Proof.
  intros * Ok Table d s e Run Recorded.
  pose proof (proj2 (service_layout_iff E h n t Ok) Recorded) as Same.
  destruct (proj2 (exceptional_transfer E h M n a t R Ok Table Same e)
    (ex_intro _ d (ex_intro _ s Run))) as (fuel & other & Fail).
  destruct (source_at_depth E M n a t R Table d (Raised s e) Run)
    as (Keep & _ & count & j & Original & _ & Size & Time & _).
  destruct (retry_step E h M a t R n fuel other e Ok Table Fail)
    as (Keep' & _ & _ & Reject & k & i & Planned & _ & Later).
  unfold same_decision in Same. rewrite Original,Planned in Same.
  injection Same as -> ->.
  exists fuel,other,j,count. split;[exact Fail|]. split;[exact Keep|]. split;[exact Keep'|].
  split;[exact Original|]. split;[exact Planned|]. split;[exact Size|].
  split;[lia|]. split;[lia|]. split;[lia|].
  exact (predicted_release _ _ _ _ _ _ _ _ Reject Planned).
Qed.

Theorem original_success : forall E h M n a t R, arena_ok h -> retry_source M a t R n ->
  forall d s z, copy_local E a d (State M n) = Some (Returned s z) ->
  ((exists ps full, records_grants E h n t ps full) <->
    planned_local E h n t a d (State M n) = Some (Returned s z)).
Proof.
  intros * Ok Table d s z Run.
  pose proof (proj1 (source_at_depth E M n a t R Table d (Returned s z) Run)) as Done.
  rewrite (placement_iff_transfer E h M n a t R Ok Table d s z Run),
    <- (original_replayable _ _ _ _ Ok).
  unfold allocations_before_exit. now rewrite Done.
Qed.
