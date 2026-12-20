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
From CppL Require Import NativeKernelRowFault NativeKernelFaultPersistence NativeKernelFirstFault NativeKernelFaultDecision NativeKernelPredictDiagnostic NativeKernelSubtractDiagnosticSpec NativeKernelSourceDiagnosis.
From CppL Require Import NativeKernelObservedDiagnosis.
From CppL Require Import NativeKernelPredictedPhase.
From CppL Require Import NativeKernelRejectedWalk.
From CppL Require Import NativeKernelErrorReceipt.
From CppL Require Import NativeKernelErrorDelivery.
From CppL Require Import NativeKernelErrorCopy NativeKernelErrorResults.
From CppL Require Import NativeKernelArithmeticReplay NativeKernelCopyRetries NativeKernelObservedRecovery.
From CppL Require Import NativeKernelArithmeticScope NativeKernelDiagnosedAttempts.
From CppL Require Import NativeKernelReplayAttempts.
From CppL Require Import NativeKernelReplayCut.
From CppL Require Import NativeKernelReplayComplete NativeKernelReplayCharges.
From CppL Require Import NativeKernelReplayBoundaries NativeKernelReplayObservations NativeKernelAttemptUniqueness.
From CppL Require Import NativeKernelSourcePrediction NativeKernelSourceTransfer NativeKernelCapacityProbe NativeKernelCapacityMatch NativeKernelServicePartition NativeKernelOriginalGrants NativeKernelServiceLayout NativeKernelMissingPosition NativeKernelRecordedSource.
From CppL Require Import NativeKernelReplayOpening.
From CppL Require Import NativeKernelSourcePrefix NativeKernelPeakGrants.
From CppL Require Import NativeKernelReleasedCapacity.
From CppL Require Import NativeKernelReservationRoom.
From CppL Require Import NativeKernelFirstShort NativeKernelShortBatch NativeKernelInputRevocation.
From CppL Require Import NativeKernelReplayAvailable NativeKernelReplayTotal.
From CppL Require Import NativeKernelSourcePrefixes.
From CppL Require Import NativeKernelAssessReplay.
From CppL Require Import NativeKernelAssessmentEvidence.
From CppL Require Import NativeKernelAssessmentFailure.
From CppL Require Import NativeKernelAssessmentRestore NativeKernelCoveredSeries.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem covered_after_events : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall tail g k clocks, audit_events (log ++ tail) = Some g -> m <= k ->
  (assess_replay E low under args (log ++ tail) ids data V k p q M n a b clocks = ServiceCovered <->
   Forall (keeps ids) tail /\ Forall (fun j => n <= j) clocks /\
   space_for E (inventory g) (peak_grants E t clocks)).
Proof.
  intros * Scan tail g k clocks Log Later. split.
  - intros Ready.
    destruct (checked_inputs E low under args (log ++ tail) ids data V k p q M n a b clocks ltac:(congruence) ltac:(congruence))
      as (heap & im' & other & A & i & left & B & j & right & v & w & _ & Read).
    destruct (observation_stable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan tail k _ _ _ Later Read) as (Same & Both & Kept).
    assert (t = v) by congruence. subst t.
    rewrite (checked_clocks E low under args (log ++ tail) ids data V k p q M n a b im' other A i left B j right v w
      Read g clocks Log),assessed_ready,schedule_space in Ready.
    exact (conj Kept Ready).
  - intros (Kept & Legal & Room).
    destruct (proj1 (observation_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan _ _ _ Log Later) Kept) as [other Read].
    rewrite (checked_clocks E low under args (log ++ tail) ids data V k p q M n a b im other R x l D y r t u
      Read g clocks Log),assessed_ready,schedule_space.
    exact (conj Legal Room).
Qed.

Theorem coverage_after_drop : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h id addr g clocks, audit_events log = Some h ->
  arena_step h (DropBlock id addr) = Some g ->
  assess_replay E low under args log ids data V m p q M n a b clocks = ServiceCovered ->
  (assess_replay E low under args (log ++ [DropBlock id addr]) ids data V m p q M n a b clocks = ServiceCovered <->
    ~ In id ids).
Proof.
  intros * Scan * Log Drop Ready.
  assert (After : audit_events (log ++ [DropBlock id addr]) = Some g).
  { unfold audit_events in *. rewrite replay_append,Log. cbn [replay_events]. now rewrite Drop. }
  rewrite (covered_after_events E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ _ After (le_n _)).
  rewrite (checked_clocks E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Log),assessed_ready in Ready.
  split.
  - intros [Kept _]. apply Forall_cons_iff in Kept as [Keep _]. exact Keep.
  - intros Other. split;[constructor;[exact Other|constructor]|].
    split;[exact (proj1 Ready)|]. apply schedule_space.
    exact (release_schedule _ _ _ _ _ (after_drop_inventory _ _ _ _ (audited_arena _ _ Log) Drop)
      (proj2 Ready)).
Qed.

Theorem coverage_after_grant : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h id block g clocks, audit_events log = Some h ->
  arena_step h (GrantBlock id block) = Some g ->
  assess_replay E low under args log ids data V m p q M n a b clocks = ServiceCovered ->
  (assess_replay E low under args (log ++ [GrantBlock id block]) ids data V m p q M n a b clocks = ServiceCovered <->
    space_for E (inventory g) (peak_grants E t clocks)).
Proof.
  intros * Scan * Log Grant Ready.
  assert (After : audit_events (log ++ [GrantBlock id block]) = Some g).
  { unfold audit_events in *. rewrite replay_append,Log. cbn [replay_events]. now rewrite Grant. }
  rewrite (covered_after_events E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ _ After (le_n _)).
  rewrite (checked_clocks E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Log),assessed_ready in Ready.
  split;[intros (_ & _ & Room);exact Room|].
  intros Room. split;[constructor;constructor|exact (conj (proj1 Ready) Room)].
Qed.
