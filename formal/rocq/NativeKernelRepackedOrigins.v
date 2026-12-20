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
From CppL Require Import NativeKernelOpenInventory NativeKernelTracePressure NativeKernelScopedPressure NativeKernelPressureSegments NativeKernelPressureAlarm NativeKernelAlarmPosition NativeKernelScopedAlarm NativeKernelPressurePool NativeKernelImageClearance NativeKernelOwnerStorage NativeKernelTicketShape NativeKernelIdleSlots NativeKernelTicketRemoval NativeKernelSlotAssignment NativeKernelPoolFeasibility NativeKernelPoolExecution NativeKernelScopedAssignment NativeKernelPoolShortage NativeKernelNodeTrace NativeKernelNodeNecessity NativeKernelRepackNodes NativeKernelCanonicalNodes NativeKernelTicketPressure NativeKernelPoolGrowth NativeKernelPressureDiagnosis NativeKernelRepackPrefix NativeKernelNodeRows NativeKernelSettledNodes NativeKernelAssessedSubtraction.
From CppL Require Import NativeKernelCopyWater.
From CppL Require Import NativeKernelArithmeticNodes NativeKernelBatchPressure NativeKernelRepackLifetimes.
From CppL Require Import NativeKernelBatchAssignment NativeKernelAllocateBatches NativeKernelReplayPressure.
From CppL Require Import NativeKernelClosedBatches NativeKernelVisiblePressure.
From CppL Require Import NativeKernelMatchedAttempts NativeKernelPeakOccupancy NativeKernelAddressMinimum.
From CppL Require Import NativeKernelPoolSnapshots NativeKernelReplayOptimum.
From CppL Require Import NativeKernelMemoryImage NativeKernelUniqueBase NativeKernelAddressEvent NativeKernelAddressLog.
From CppL Require Import NativeKernelDistinctBase NativeKernelNumberRecovery NativeKernelNumberStream NativeKernelGrantOrdinal.
From CppL Require Import NativeKernelGrantPosition NativeKernelGrantOccurrence NativeKernelAddressReuse NativeKernelOriginList.
From CppL Require Import NativeKernelOwnerOrigins NativeKernelLiveOrigin NativeKernelImageContinuation NativeKernelImagePositions.
From CppL Require Import NativeKernelReleaseOrigin NativeKernelTaggedTrace NativeKernelTagCompleteness NativeKernelLifetimeAudit.
From CppL Require Import NativeKernelAuditPositions.
From CppL Require Import NativeKernelAssessedLayout NativeKernelAddressImage NativeKernelLifetimeSource NativeKernelOriginProtection NativeKernelLifetimeImage NativeKernelLifetimeSnapshot NativeKernelLifetimePrefixes NativeKernelOriginShape.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem extensions_same_origins : forall raw log h, audit_lifetimes raw = Some (log,h) ->
  forall xs ys final, same_tickets xs ys ->
  replay_events h xs = Some final -> replay_events h ys = Some final ->
  exists first second,
    audit_lifetimes (raw ++ first) = Some (log ++ xs,final) /\
    audit_lifetimes (raw ++ second) = Some (log ++ ys,final) /\
    same_origins first second.
Proof.
  intros * Run xs ys final Same A B.
  destruct (lifetime_extendable _ _ _ Run _ _ A) as (first & One & _).
  destruct (lifetime_extendable _ _ _ Run _ _ B) as (second & Two & _).
  exists first,second. split;[assumption|]. split;[assumption|].
  apply (lifetime_extension _ _ _ Run) in One as (p & P & Left).
  apply (lifetime_extension _ _ _ Run) in Two as (q & Q & Right).
  apply app_inv_head in P,Q. subst p q.
  apply lifetimes_exact in Left,Right. destruct Left as [Names _]. destruct Right as [Other _].
  apply origins_inverse in Names,Other.
  exact (ticket_origins _ _ Same (strip_origins raw) (strip_origins raw) eq_refl _ _ Names Other).
Qed.

Theorem closed_origins : forall raw log h, audit_lifetimes raw = Some (log,h) ->
  forall events final, scoped_run h events final [] ->
  exists more, audit_lifetimes (raw ++ more) = Some (log ++ events,final) /\
    forall positions ids, owner_numbers (strip_origins raw) positions = Some ids ->
    (forall id, In id ids -> In id (map fst (active h))) ->
    Forall (retains positions) more.
Proof.
  intros * Run events final Scope.
  destruct (lifetime_extendable _ _ _ Run _ _ (proj1 (proj2 Scope))) as (more & Valid & _).
  exists more. split;[assumption|].
  intros positions ids Keys Subset.
  apply (lifetime_extension _ _ _ Run) in Valid as (updates & Eq & Tail).
  apply app_inv_head in Eq. subst updates. apply lifetimes_exact in Tail as [Tags _].
  rewrite (retained_trace _ _ _ Tags _ _ Keys).
  pose proof (scoped_keeps _ _ _ _ Scope) as Keep.
  eapply Forall_impl;[|exact Keep]. intros [id b|id addr];cbn [keeps];[auto|].
  intros No Inside. exact (No (Subset _ Inside)).
Qed.

Theorem replay_same_origins : forall E h events final,
  scoped_run h events final [] -> forall actions pool,
  repack_nodes E h events = Some (actions,pool) ->
  forall raw log, audit_lifetimes raw = Some (log,h) ->
  exists first second,
    audit_lifetimes (raw ++ first) = Some (log ++ events,final) /\
    audit_lifetimes (raw ++ second) = Some (log ++ actions,final) /\
    same_origins first second.
Proof.
  intros * Scope actions pool Hit raw log Run.
  exact (extensions_same_origins _ _ _ Run _ _ _
    (proj1 (repack_run _ _ _ _ Scope _ _ _ Hit)) (proj1 (proj2 Scope))
    (proj1 (proj2 (repack_closed _ _ _ Scope _ _ _ Hit)))).
Qed.

Theorem replay_source_indices : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final ->
  arena_ok h ->
  forall ps actions pool, allocate_batches E h batches = Some (ps,actions,pool) ->
  forall raw log, audit_lifetimes raw = Some (log,h) ->
  exists first second,
    audit_lifetimes (raw ++ first) = Some (log ++ List.concat batches,final) /\
    audit_lifetimes (raw ++ second) = Some (log ++ List.concat actions,final) /\
    same_origins first second.
Proof.
  intros * Run OK ps actions pool Hit raw log Valid.
  pose proof (proj1 (replay_series_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run OK)) as Scope.
  exact (replay_same_origins _ _ _ _ Scope _ _ (batch_repack _ _ _ _ _ _ Hit) _ _ Valid).
Qed.
