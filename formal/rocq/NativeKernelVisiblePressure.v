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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem visible_pressure : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h prefix mid local, audit_events log = Some h -> scoped_run h prefix mid local ->
  forall k, m <= k ->
  exists newer, audit_events (log ++ prefix) = Some mid /\
    active mid = newer ++ active h /\
    observe_pair E low under args (log ++ prefix) ids data V k p q M n a b =
      Some (im,newer ++ extra,(((R,x),l),((D,y),r),(t,u))) /\
    table_snapshot mid ids im (newer ++ extra) l R t /\
    table_snapshot mid ids im (newer ++ extra) r D u /\
    length newer = final_load 0 prefix.
Proof.
  intros * Scan h prefix mid local Log Part k Time.
  destruct (observation_reserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan
    _ _ _ _ _ Log Part Time) as (newer & Same & P & Next).
  assert (Before : audit_events (log ++ prefix) = Some mid).
  { unfold audit_events in *. rewrite replay_append,Log. exact (proj1 (proj2 Part)). }
  destruct (observed_snapshots E low under args (log ++ prefix) ids data V k p q M n a b im
    (newer ++ extra) R x l D y r t u Next _ Before) as [Left Right].
  exists newer. split;[assumption|]. split;[assumption|]. split;[assumption|].
  split;[assumption|]. split;[assumption|].
  now rewrite (scoped_load _ _ _ _ Part),<- (Permutation_length P).
Qed.

Theorem visible_peak : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h events last local, audit_events log = Some h -> scoped_run h events last local ->
  exists prefix suffix mid newer, events = prefix ++ suffix /\
    audit_events (log ++ prefix) = Some mid /\
    active mid = newer ++ active h /\
    table_snapshot mid ids im (newer ++ extra) l R t /\
    table_snapshot mid ids im (newer ++ extra) r D u /\
    length newer = high_water 0 events.
Proof.
  intros * Scan h events last local Log Run.
  destruct (peak_achieved _ _ _ _ Run) as (prefix & suffix & mid & held & Cut & Part & At).
  destruct (visible_pressure E low under args log ids data V m p q M n a b im extra R x l D y r t u
    Scan _ _ _ _ Log Part m (le_n _)) as (newer & Replay & Active & _ & Left & Right & Size).
  rewrite (scoped_load _ _ _ _ Part),At in Size.
  exists prefix,suffix,mid,newer. exact (conj Cut (conj Replay (conj Active (conj Left (conj Right Size))))).
Qed.

Theorem repacked_snapshot : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h events last local, audit_events log = Some h -> scoped_run h events last local ->
  forall actions pool, repack_nodes E h events = Some (actions,pool) ->
  forall i k, i <= length events -> m <= k ->
  exists mid changed newer,
    audit_events (log ++ firstn i events) = Some mid /\
    audit_events (log ++ firstn i actions) = Some changed /\
    same_live_keys mid changed /\ active changed = newer ++ active h /\
    observe_pair E low under args (log ++ firstn i actions) ids data V k p q M n a b =
      Some (im,newer ++ extra,(((R,x),l),((D,y),r),(t,u))) /\
    table_snapshot changed ids im (newer ++ extra) l R t /\
    table_snapshot changed ids im (newer ++ extra) r D u /\
    length newer = final_load 0 (firstn i events).
Proof.
  intros * Scan h events last local Log Run actions pool Hit i k Le Time.
  destruct (scoped_prefix _ _ _ _ Run _ _ (eq_sym (firstn_skipn i events)))
    as (mid & orig & Part & _).
  destruct (repack_firstn _ _ _ _ Run _ _ _ Hit i Le) as (small & Head).
  destruct (repack_run _ _ _ _ Part _ _ _ Head) as (Same & _ & Check & Match).
  destruct (visible_pressure E low under args log ids data V m p q M n a b im extra R x l D y r t u
    Scan _ _ _ _ Log Check k Time) as (newer & After & Active & Next & Left & Right & Size).
  rewrite <- (proj1 (same_tickets_pressure _ _ Same 0)) in Size.
  exists mid,(repacked h (firstn i events) small),newer. split.
  - unfold audit_events in *. rewrite replay_append,Log. exact (proj1 (proj2 Part)).
  - exact (conj After (conj Match (conj Active (conj Next (conj Left (conj Right Size)))))).
Qed.

Theorem repacked_history : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h events last, audit_events log = Some h -> scoped_run h events last [] ->
  forall actions pool, repack_nodes E h events = Some (actions,pool) ->
  forall k, m <= k ->
  observe_pair E low under args (log ++ actions) ids data V k p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))).
Proof.
  intros * Scan h events last Log Run actions pool Hit k Time.
  destruct (visible_pressure E low under args log ids data V m p q M n a b im extra R x l D y r t u
    Scan _ _ _ _ Log (repack_closed _ _ _ Run _ _ _ Hit) k Time)
    as (newer & _ & _ & Next & _ & _ & Size).
  rewrite (closed_load _ _ _ (repack_closed _ _ _ Run _ _ _ Hit)) in Size.
  apply length_zero_iff_nil in Size. now subst newer.
Qed.
