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


Theorem lifetime_size : forall raw events h, audit_lifetimes raw = Some (events,h) ->
  length events = length raw.
Proof. intros * Run. exact (translated_size _ _ _ (proj1 (proj1 (lifetimes_exact _ _ _ _ _) Run))). Qed.

Theorem lifetime_update_size : forall raw events h, audit_lifetimes raw = Some (events,h) ->
  forall more updates last, audit_lifetimes (raw ++ more) = Some (events ++ updates,last) ->
  length updates = length more.
Proof.
  intros * Run more updates last Full.
  pose proof (lifetime_size _ _ _ Full) as L. rewrite !length_app in L.
  pose proof (lifetime_size _ _ _ Run). lia.
Qed.

Theorem lifetime_update_head : forall raw events h, audit_lifetimes raw = Some (events,h) ->
  forall more updates last, audit_lifetimes (raw ++ more) = Some (events ++ updates,last) ->
  forall k, exists t,
    audit_lifetimes (raw ++ firstn k more) = Some (events ++ firstn k updates,t) /\
    replay_events h (firstn k updates) = Some t.
Proof.
  intros * Run more updates last Full k.
  destruct (lifetime_head _ _ _ Full (length raw + k)) as (t & Head).
  pose proof (lifetime_size _ _ _ Run) as Size.
  assert (A : firstn (length raw + k) raw = raw) by (apply firstn_all2;lia).
  assert (B : firstn (length raw + k) events = events) by (apply firstn_all2;lia).
  rewrite !firstn_app,A,B in Head.
  replace (length raw + k - length raw) with k in Head by lia.
  replace (length raw + k - length events) with k in Head by lia.
  exists t. split;[assumption|].
  pose proof (proj2 (lifetime_projection _ _ _ Head)) as Valid.
  pose proof (proj2 (lifetime_projection _ _ _ Run)) as Start.
  unfold audit_events in Valid,Start. rewrite replay_append,Start in Valid.
  exact Valid.
Qed.

Theorem lifetime_update_state : forall raw events h, audit_lifetimes raw = Some (events,h) ->
  forall more updates last, audit_lifetimes (raw ++ more) = Some (events ++ updates,last) ->
  forall k t, replay_events h (firstn k updates) = Some t ->
    audit_lifetimes (raw ++ firstn k more) = Some (events ++ firstn k updates,t).
Proof.
  intros * Run more updates last Full k t Step.
  destruct (lifetime_update_head _ _ _ Run _ _ _ Full k) as (mid & Head & Replay).
  rewrite Step in Replay. injection Replay as <-. exact Head.
Qed.

Theorem tagged_cut_agreement : forall raw events h, audit_lifetimes raw = Some (events,h) ->
  forall E xs last ys pool first second,
  scoped_run h xs last [] -> repack_nodes E h xs = Some (ys,pool) ->
  audit_lifetimes (raw ++ first) = Some (events ++ xs,last) ->
  audit_lifetimes (raw ++ second) = Some (events ++ ys,last) ->
  forall k, exists left right,
    audit_lifetimes (raw ++ firstn k first) = Some (events ++ firstn k xs,left) /\
    audit_lifetimes (raw ++ firstn k second) = Some (events ++ firstn k ys,right) /\
    same_live_keys left right.
Proof.
  intros * Begin E xs last ys pool first second Scope Hit A B k.
  destruct (repack_at _ _ _ _ Scope _ _ _ Hit k) as (left & right & L & R & Keys).
  exists left,right.
  exact (conj (lifetime_update_state _ _ _ Begin _ _ _ A _ _ L)
    (conj (lifetime_update_state _ _ _ Begin _ _ _ B _ _ R) Keys)).
Qed.

Theorem tagged_attempt_boundary : forall raw log h, audit_lifetimes raw = Some (log,h) ->
  forall xs ys final, matched_batches h xs ys final ->
  forall first second,
  audit_lifetimes (raw ++ first) = Some (log ++ List.concat xs,final) ->
  audit_lifetimes (raw ++ second) = Some (log ++ List.concat ys,final) ->
  forall count, exists mid,
    let left := List.concat (firstn count xs) in
    let right := List.concat (firstn count ys) in
    audit_lifetimes (raw ++ firstn (length left) first) = Some (log ++ left,mid) /\
    audit_lifetimes (raw ++ firstn (length right) second) = Some (log ++ right,mid).
Proof.
  intros * Begin xs ys final Match first second A B count.
  destruct (matched_cut _ _ _ _ Match count) as (mid & Before & _).
  destruct (matched_replay _ _ _ _ Before) as [L R].
  assert (Head : forall batches : list (list allocation_action),
    firstn (length (List.concat (firstn count batches))) (List.concat batches) =
    List.concat (firstn count batches)).
  { intros batches. assert (Split : List.concat batches =
      List.concat (firstn count batches) ++ List.concat (skipn count batches)).
    { now rewrite <- concat_app,firstn_skipn. }
    rewrite Split,firstn_app,firstn_all,Nat.sub_diag,app_nil_r. reflexivity. }
  exists mid. split.
  - pose proof (lifetime_update_head _ _ _ Begin _ _ _ A (length (List.concat (firstn count xs)))) as H.
    rewrite Head in H. destruct H as (t & Hit & Step). rewrite L in Step. injection Step as <-. exact Hit.
  - pose proof (lifetime_update_head _ _ _ Begin _ _ _ B (length (List.concat (firstn count ys)))) as H.
    rewrite Head in H. destruct H as (t & Hit & Step). rewrite R in Step. injection Step as <-. exact Hit.
Qed.
