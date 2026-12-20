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
From CppL Require Import NativeKernelLedgerTags NativeKernelRepackedOrigins NativeKernelLifetimeAssessment.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem lifetime_layout : forall E low under args raw positions data V m p q M n a b clocks sc env,
  assess_lifetimes E low under args raw positions data V m p q M n a b clocks = ServiceCovered ->
  exists log ids h im extra R x l D y r t u os last batches final ps actions pool first second,
    label_owners raw positions = Some (log,ids) /\
    audit_lifetimes raw = Some (log,h) /\
    lifetime_pair E low under args raw positions data V m p q M n a b =
      Some (im,extra,(((R,x),l),((D,y),r),(t,u))) /\
    replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final /\
    source_prefixes E M a t h clocks batches /\
    length os = length clocks /\ memory last = V /\
    ~ In Undefined os /\ ~ In Terminated os /\
    (forall s result, In (Returned s result) os -> result = predict_answer R D x y) /\
    (forall s e, In (Raised s e) os -> only_allocation e /\ served E e) /\
    allocate_batches E h batches = Some (ps,actions,pool) /\
    smallest_plan E h batches ps actions /\
    length ps = batch_peak batches /\ length ps <= length R + length D /\
    matched_batches h batches actions final /\
    audit_lifetimes (raw ++ first) = Some (log ++ List.concat batches,final) /\
    audit_lifetimes (raw ++ second) = Some (log ++ List.concat actions,final) /\
    same_origins first second /\
    Forall (retains positions) first /\ Forall (retains positions) second /\
    (forall k, m <= k ->
      lifetime_pair E low under args (raw ++ second) positions data V k p q M n a b =
        Some (im,extra,(((R,x),l),((D,y),r),(t,u)))).
Proof.
  intros * Valid. apply assessment_covered in Valid as (log & ids & Label & Input).
  destruct (assessed_layout E low under args log ids data V m p q M n a b clocks sc env Input)
    as (h & im & extra & R & x & l & D & y & r & t & u & os & last & batches & final &
      ps & actions & pool & Log & Scan & Run & Prefix & Size & Memory & Safe & NoStop &
      Answer & Errors & Hit & Optimal & Peak & Bound & Matched & Audit & Retired & Restore).
  destruct (proj1 (proj1 (label_parts _ _ _ _) Label)) as (start & Tagged).
  pose proof (proj2 (lifetime_projection _ _ _ Tagged)) as History.
  rewrite Log in History. injection History as <-.
  pose proof (audited_arena _ _ Log) as OK.
  destruct (replay_source_indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run OK _ _ _ Hit _ _ Tagged)
    as (first & second & Left & Right & Origins).
  pose proof (proj1 (replay_series_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run OK)) as Scope.
  pose proof (proj1 (batch_typed _ _ _ Scope _ _ _ _ Hit)) as Second.
  pose proof (proj1 (proj1 (observation_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ) Scan)) as Read.
  pose proof (ledger_retains _ _ _ _ _ _ _ _ _ _ _ _ Label Read Log _ _ _ _ Scope Left) as Keep.
  pose proof (ledger_retains _ _ _ _ _ _ _ _ _ _ _ _ Label Read Log _ _ _ _ Second Right) as Preserve.
  exists log,ids,h,im,extra,R,x,l,D,y,r,t,u,os,last,batches,final,ps,actions,pool,first,second.
  split;[assumption|]. split;[assumption|]. split;[unfold lifetime_pair;now rewrite Label|].
  do 18 (split;[assumption|]).
  intros k Time. unfold lifetime_pair. rewrite (lifetime_update _ _ _ _ Label _ _ _ Right).
  exact (Restore _ Time).
Qed.
