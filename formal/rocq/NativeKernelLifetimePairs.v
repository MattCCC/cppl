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
From CppL Require Import NativeKernelLifetimeAssessment NativeKernelRepackedOrigins.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem lifetime_observation : forall E low under args raw positions data V m p q M n a b im extra decoded,
  lifetime_pair E low under args raw positions data V m p q M n a b = Some (im,extra,decoded) <->
    exists log ids, label_owners raw positions = Some (log,ids) /\
      observe_pair E low under args log ids data V m p q M n a b = Some (im,extra,decoded).
Proof.
  unfold lifetime_pair. intros. split.
  - destruct (label_owners raw positions) as [[log ids]|];[|discriminate].
    intros Check. now exists log,ids.
  - intros (log & ids & -> & Check). assumption.
Qed.

Theorem lifetime_covered_history : forall E low under args log ids data V m p q M n a b clocks,
  assess_replay E low under args log ids data V m p q M n a b clocks = ServiceCovered ->
  exists raw positions, label_owners raw positions = Some (log,ids) /\
    assess_lifetimes E low under args raw positions data V m p q M n a b clocks = ServiceCovered.
Proof.
  intros * Check.
  destruct (checked_inputs E low under args log ids data V m p q M n a b clocks
    ltac:(congruence) ltac:(congruence))
    as (h & im & extra & R & x & l & D & y & r & t & u & _ & Scan).
  destruct (lift_observation E low under args log ids data V m p q M n a b im extra _ Scan)
    as (raw & positions & Label & _).
  exists raw,positions. split;[assumption|]. now rewrite (assessment_labels _ _ _ _ Label).
Qed.

Theorem lifetime_pair_after : forall E low under args raw positions data V m p q M n a b im extra decoded,
  lifetime_pair E low under args raw positions data V m p q M n a b = Some (im,extra,decoded) ->
  forall more updates final, audit_lifetimes (raw ++ more) = Some (updates,final) ->
    (Forall (retains positions) more <->
     exists other, lifetime_pair E low under args (raw ++ more) positions data V m p q M n a b =
       Some (im,other,decoded)).
Proof.
  intros * Scan more updates final Run. apply lifetime_pair_exact in Scan as [Image Check].
  rewrite (lifetime_preservation _ _ _ _ _ _ _ _ _ Image _ _ _ Run).
  split;intros (other & Hit);exists other.
  - now apply lifetime_pair_exact.
  - now apply lifetime_pair_exact in Hit as [Hit _].
Qed.

Theorem lifetime_pair_stable : forall E low under args raw positions data V m p q M n a b im extra decoded,
  lifetime_pair E low under args raw positions data V m p q M n a b = Some (im,extra,decoded) ->
  forall more view other pair,
  lifetime_pair E low under args (raw ++ more) positions data V m p q M n a b = Some (view,other,pair) ->
  im = view /\ decoded = pair /\ Forall (retains positions) more.
Proof.
  intros * Scan more view other pair Next.
  apply lifetime_pair_exact in Scan as [Image Check]. apply lifetime_pair_exact in Next as [After New].
  destruct (lifetime_stable _ _ _ _ _ _ _ _ _ Image _ _ _ After) as [-> Keeps].
  split;[reflexivity|]. split;[congruence|assumption].
Qed.

Theorem lifetime_pair_revoked : forall E low under args raw positions data V m p q M n a b im extra decoded,
  lifetime_pair E low under args raw positions data V m p q M n a b = Some (im,extra,decoded) ->
  forall more i addr, In i positions -> In (ReturnFrom i addr) more ->
  forall k clocks, assess_lifetimes E low under args (raw ++ more) positions data V k p q M n a b clocks =
    match audit_lifetimes (raw ++ more) with None => InvalidHistory | Some _ => UnreadableInputs end.
Proof.
  intros * Scan more i addr Selected Dropped k clocks. apply lifetime_pair_exact in Scan as [Image _].
  pose proof (lifetime_drop_reject _ _ _ _ _ _ _ _ _ Image _ _ _ Selected Dropped) as Reject.
  destruct (audit_lifetimes (raw ++ more)) as [[events last]|] eqn:Test.
  - apply assessment_unreadable. split;[congruence|].
    destruct (lifetime_pair E low under args (raw ++ more) positions data V k p q M n a b)
      as [[[view other] pair]|] eqn:After;[|reflexivity].
    apply lifetime_pair_exact in After as [Next _]. congruence.
  - now apply assessment_invalid.
Qed.
