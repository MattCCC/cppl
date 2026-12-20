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
From CppL Require Import NativeKernelRepackedOrigins.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem owner_history_extension : forall raw positions log ids,
  label_owners raw positions = Some (log,ids) ->
  forall more updates final,
  audit_lifetimes (raw ++ more) = Some (log ++ updates,final) ->
  Forall (keeps ids) updates -> Forall (retains positions) more.
Proof.
  intros * Label more updates final End Safe.
  apply label_parts in Label as [[h Read] Keys].
  apply (lifetime_extension _ _ _ Read) in End as (xs & Eq & Tail).
  apply app_inv_head in Eq. subst xs.
  apply lifetimes_exact in Tail as [Tags _].
  now apply (proj2 (retained_trace _ _ _ Tags _ _ Keys)).
Qed.

Theorem image_reserved_ids : forall E low under owners log ids data im extra h,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some h -> forall id, In id ids -> In id (map fst (active h)).
Proof.
  intros * Image Log id Member.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Image) as (t & selected & Run & Got & _).
  rewrite Log in Run. injection Run as <-.
  destruct (gather_partition _ _ _ _ Got) as (Keys & Perm).
  eapply Permutation_in;[exact (Permutation_sym (Permutation_map (@fst nat block) Perm))|].
  rewrite map_app,Keys. apply in_or_app. now left.
Qed.

Theorem ledger_retains : forall E low under owners raw positions data im extra log ids h,
  label_owners raw positions = Some (log,ids) ->
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some h ->
  forall updates final local more, scoped_run h updates final local ->
  audit_lifetimes (raw ++ more) = Some (log ++ updates,final) ->
    Forall (retains positions) more.
Proof.
  intros * Label Image Log updates final local more Scope End.
  apply (owner_history_extension _ _ _ _ Label _ _ _ End).
  eapply Forall_impl;[|exact (scoped_keeps _ _ _ _ Scope)].
  intros [id b|id addr];cbn [keeps];[auto|].
  intros No Selected. exact (No (image_reserved_ids _ _ _ _ _ _ _ _ _ _ Image Log id Selected)).
Qed.

Theorem lifetime_scoped_after : forall E low under owners raw positions data im extra log ids h,
  label_owners raw positions = Some (log,ids) ->
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some h ->
  forall updates final more, scoped_run h updates final [] ->
  audit_lifetimes (raw ++ more) = Some (log ++ updates,final) ->
    lifetime_image E low under owners (raw ++ more) positions data = Some (im,extra).
Proof.
  intros * Label Image Log updates final more Scope End.
  unfold lifetime_image. rewrite (lifetime_update _ _ _ _ Label _ _ _ End).
  exact (scoped_recovery _ _ _ _ _ _ _ _ _ _ _ _ Image Log Scope).
Qed.

Theorem lifetime_scoped_prefix : forall E low under owners raw positions data im extra log ids h,
  label_owners raw positions = Some (log,ids) ->
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some h ->
  forall updates final local more, scoped_run h updates final local ->
  audit_lifetimes (raw ++ more) = Some (log ++ updates,final) ->
  forall p q, more = p ++ q ->
    exists other, lifetime_image E low under owners (raw ++ p) positions data = Some (im,other).
Proof.
  intros * Label Image Log updates final local more Scope End p q Cut.
  pose proof (ledger_retains _ _ _ _ _ _ _ _ _ _ _ _ Label Image Log _ _ _ _ Scope End) as Safe.
  rewrite Cut in Safe,End. apply Forall_app in Safe as [Left _].
  rewrite app_assoc in End.
  destruct (lifetime_cut _ _ _ End _ _ eq_refl) as (xs & ys & mid & _ & Run & _).
  assert (Start : lifetime_image E low under owners raw positions data = Some (im,extra)).
  { unfold lifetime_image. now rewrite Label. }
  exact (proj1 (lifetime_preservation _ _ _ _ _ _ _ _ _ Start _ _ _ Run) Left).
Qed.
