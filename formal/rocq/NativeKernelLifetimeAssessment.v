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


Definition lifetime_pair E low under args raw positions data V m p q M n a b :=
  match label_owners raw positions with
  | None => None
  | Some (log,ids) => observe_pair E low under args log ids data V m p q M n a b
  end.

Definition assess_lifetimes E low under args raw positions data V m p q M n a b clocks :=
  match audit_lifetimes raw with
  | None => InvalidHistory
  | Some (events,_) =>
      match owner_numbers (strip_origins raw) positions with
      | None => UnreadableInputs
      | Some ids => assess_replay E low under args events ids data V m p q M n a b clocks
      end
  end.

Theorem lifetime_pair_exact : forall E low under args raw positions data V m p q M n a b im extra decoded,
  lifetime_pair E low under args raw positions data V m p q M n a b = Some (im,extra,decoded) <->
  lifetime_image E low under (owners_of V args) raw positions data = Some (im,extra) /\
  check_nested E low under args im V m p q M n a b = Some decoded.
Proof.
  unfold lifetime_pair,lifetime_image. intros.
  destruct (label_owners raw positions) as [[log ids]|];[apply observation_exact|].
  split;[discriminate|intros [Eq _];discriminate].
Qed.

Theorem lift_observation : forall E low under args log ids data V m p q M n a b im extra decoded,
  observe_pair E low under args log ids data V m p q M n a b = Some (im,extra,decoded) ->
  exists raw positions, label_owners raw positions = Some (log,ids) /\
    lifetime_pair E low under args raw positions data V m p q M n a b = Some (im,extra,decoded).
Proof.
  intros * Scan. pose proof (proj1 (proj1 (observation_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Scan))
    as Read. destruct (lifetime_image_complete _ _ _ _ _ _ _ _ _ Read)
    as (raw & positions & Label & _).
  exists raw,positions. split;[assumption|]. unfold lifetime_pair. now rewrite Label.
Qed.

Theorem assessment_labels : forall raw positions events ids, label_owners raw positions = Some (events,ids) ->
  forall E low under args data V m p q M n a b clocks,
  assess_lifetimes E low under args raw positions data V m p q M n a b clocks =
  assess_replay E low under args events ids data V m p q M n a b clocks.
Proof.
  intros * Label E low under args data V m p q M n a b clocks.
  apply label_parts in Label as [[h Read] Keys]. unfold assess_lifetimes. now rewrite Read,Keys.
Qed.

Theorem assessment_invalid : forall E low under args raw positions data V m p q M n a b clocks,
  assess_lifetimes E low under args raw positions data V m p q M n a b clocks = InvalidHistory <->
  audit_lifetimes raw = None.
Proof.
  intros. unfold assess_lifetimes.
  destruct (audit_lifetimes raw) as [[events h]|] eqn:Step;[|now split].
  destruct (owner_numbers (strip_origins raw) positions) as [ids|];[|split;discriminate].
  rewrite invalid_history_iff,(proj2 (lifetime_projection _ _ _ Step)). split;discriminate.
Qed.

Theorem assessment_unreadable : forall E low under args raw positions data V m p q M n a b clocks,
  assess_lifetimes E low under args raw positions data V m p q M n a b clocks = UnreadableInputs <->
  audit_lifetimes raw <> None /\ lifetime_pair E low under args raw positions data V m p q M n a b = None.
Proof.
  intros. unfold assess_lifetimes,lifetime_pair,label_owners.
  destruct (audit_lifetimes raw) as [[events h]|] eqn:Step.
  - destruct (owner_numbers (strip_origins raw) positions) as [ids|].
    + rewrite NativeKernelAssessmentEvidence.unreadable_iff.
      split;intros [_ NoneRead];split;try assumption;try discriminate.
      exists h. exact (proj2 (lifetime_projection _ _ _ Step)).
    + split;[intros;split;[discriminate|reflexivity]|reflexivity].
  - split;[discriminate|intros [No _];contradiction].
Qed.

Theorem assessment_covered : forall E low under args raw positions data V m p q M n a b clocks,
  assess_lifetimes E low under args raw positions data V m p q M n a b clocks = ServiceCovered <->
  exists events ids, label_owners raw positions = Some (events,ids) /\
    assess_replay E low under args events ids data V m p q M n a b clocks = ServiceCovered.
Proof.
  intros. split.
  - unfold assess_lifetimes,label_owners.
    destruct (audit_lifetimes raw) as [[events h]|];[|discriminate].
    destruct (owner_numbers _ _) as [ids|];[|discriminate].
    intros Check. now exists events,ids.
  - intros (events & ids & Label & Check). now rewrite (assessment_labels _ _ _ _ Label).
Qed.
