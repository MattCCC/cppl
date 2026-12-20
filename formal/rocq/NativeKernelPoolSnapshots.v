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
From CppL Require Import NativeKernelMatchedAttempts NativeKernelPeakOccupancy.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem replay_snapshot : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall sc env h os last clocks batches final, audit_events log = Some h ->
  replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final ->
  forall ps actions pool, allocate_batches E h batches = Some (ps,actions,pool) ->
  forall i k, i <= length (List.concat batches) -> m <= k ->
  let before := firstn i (List.concat batches) in
  let after := firstn i (List.concat actions) in
  exists mid changed newer,
    audit_events (log ++ before) = Some mid /\
    audit_events (log ++ after) = Some changed /\
    same_live_keys mid changed /\ active changed = newer ++ active h /\
    observe_pair E low under args (log ++ after) ids data V k p q M n a b =
      Some (im,newer ++ extra,(((R,x),l),((D,y),r),(t,u))) /\
    table_snapshot changed ids im (newer ++ extra) l R t /\
    table_snapshot changed ids im (newer ++ extra) r D u /\
    length newer = final_load 0 before /\ length newer <= length ps.
Proof.
  intros * Scan sc env h os last clocks batches final Log Run ps actions pool Hit i k Le Time.
  pose proof (audited_arena _ _ Log) as OK.
  pose proof (proj1 (replay_series_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run OK)) as Scope.
  destruct (repacked_snapshot E low under args log ids data V m p q M n a b im extra R x l D y r t u
    Scan _ _ _ _ Log Scope _ _ (batch_repack _ _ _ _ _ _ Hit) _ _ Le Time)
    as (mid & changed & newer & A & B & Keys & Active & View & Left & Right & Size).
  pose proof (proj1 (pool_ok _ _ _ _ OK (proj1 (proj1 (batch_result _ _ _ _ _ _) Hit)))) as Count.
  exists mid,changed,newer.
  refine (conj A (conj B (conj Keys (conj Active (conj View (conj Left (conj Right (conj Size _)))))))).
  rewrite Size,Count. pose proof (water_cut (firstn i (List.concat batches))
    (skipn i (List.concat batches)) 0) as Bound. now rewrite firstn_skipn in Bound.
Qed.

Theorem replay_restored : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall sc env h os last clocks batches final, audit_events log = Some h ->
  replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final ->
  forall ps actions pool, allocate_batches E h batches = Some (ps,actions,pool) ->
  forall k, m <= k ->
    observe_pair E low under args (log ++ List.concat actions) ids data V k p q M n a b =
      Some (im,extra,(((R,x),l),((D,y),r),(t,u))).
Proof.
  intros * Scan sc env h os last clocks batches final Log Run ps actions pool Hit k Time.
  pose proof (proj1 (replay_series_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run (audited_arena _ _ Log))) as Scope.
  exact (repacked_history E low under args log ids data V m p q M n a b im extra R x l D y r t u
    Scan _ _ _ Log Scope _ _ (batch_repack _ _ _ _ _ _ Hit) k Time).
Qed.

Theorem replay_saturation : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final ->
  arena_ok h ->
  forall ps actions pool, allocate_batches E h batches = Some (ps,actions,pool) ->
  exists before after mid local,
    List.concat actions = before ++ after /\ scoped_run h before mid local /\
    Permutation (map snd local) (map (node_at E) ps).
Proof.
  intros * Run OK ps actions pool Hit.
  pose proof (proj1 (replay_series_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run OK)) as Scope.
  apply batch_result in Hit as [Plan Assign].
  destruct (pool_saturated _ _ _ _ Scope _ _ _ _ Plan (batch_flat _ _ _ _ Assign)) as
    (start & rest & before & after & mid & _ & Cut & _ & _ & _ & Perm & Check).
  now exists before,after,(repacked h start mid),(occupied mid).
Qed.

Theorem replay_consumes : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final ->
  arena_ok h ->
  forall ps actions pool, allocate_batches E h batches = Some (ps,actions,pool) ->
  forall b, In b (map (node_at E) ps) <->
    exists id, In (GrantBlock id b) (List.concat actions).
Proof.
  intros * Run OK ps actions pool Hit.
  pose proof (proj1 (replay_series_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run OK)) as Scope.
  apply batch_result in Hit as [Plan Assign].
  exact (exact_slot_set _ _ _ _ Scope _ _ _ _ Plan (batch_flat _ _ _ _ Assign)).
Qed.
