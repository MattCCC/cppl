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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem reused_pool : forall h events mid, scoped_run h events mid [] ->
  forall blocks actions pool, disjoint (blocks ++ inventory h) ->
  assign_all (empty_pool blocks) events = Some (actions,pool) ->
  scoped_run h actions mid [] /\ pool = empty_pool (idle pool) /\
  disjoint (idle pool ++ inventory mid).
Proof.
  intros * Run blocks actions pool Valid Hit.
  pose proof (scoped_assignment_run _ _ _ _ Run _ _ _ Valid Hit) as Check.
  destruct (scoped_assignment_closed _ _ _ Run _ _ _ Hit) as (Empty & Perm & Eq).
  rewrite Eq,Empty in Check. split;[assumption|]. split.
  - destruct pool as [held free]. cbn [occupied] in Empty. now subst.
  - unfold inventory. rewrite (no_local_blocks _ _ (proj2 (proj2 Run))).
    assert (P : Permutation (idle pool ++ inventory h) (blocks ++ inventory h)).
    { now apply Permutation_app_tail. }
    exact (proj2 (permute_scan _ _ P) Valid).
Qed.

Theorem matching_attempts : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final ->
  arena_ok h -> forall blocks actions pool, disjoint (blocks ++ inventory h) ->
  assign_batches (empty_pool blocks) batches = Some (actions,pool) ->
  matched_batches h batches actions final.
Proof.
  intros * Run. induction Run as [s h|s depth o rest last h k clocks first mid tail final
    Done Answer Table Call More IH]; intros OK blocks actions pool Valid Hit.
  - injection Hit as <- <-. constructor.
  - apply batch_assign_cons in Hit as (before & slots & after & -> & Step & End).
    pose proof (proj1 (arithmetic_scope E im extra sc env M k a b t u (memory s) (next s)
      R D x y r h first mid Call OK)) as Scope.
    destruct (reused_pool _ _ _ Scope _ _ _ Valid Step) as (Check & Eq & Safe).
    rewrite Eq in End. econstructor.
    + exact (proj1 (assign_trace _ _ _ _ Step)).
    + exact Scope.
    + exact Check.
    + exact (IH (proj1 (proj2 (proj2 Scope))) _ _ _ Safe End).
Qed.

Theorem replay_allocate : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final ->
  arena_ok h ->
  exists ps actions pool, allocate_batches E h batches = Some (ps,actions,pool).
Proof.
  intros * Run OK.
  pose proof (proj1 (replay_series_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run OK)) as Scope.
  destruct (replay_pool_exists _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run OK) as (ps & Plan & _).
  destruct (repack_ready _ _ _ _ Scope E (proj1 (pool_space _ _ _) (ex_intro _ ps Plan)))
    as (actions & pool & Hit).
  destruct (batch_complete _ _ _ _ _ Hit) as (slots & pieces & Done & _).
  now exists slots,pieces,pool.
Qed.

Theorem replay_matched : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final ->
  arena_ok h ->
  forall ps actions pool, allocate_batches E h batches = Some (ps,actions,pool) ->
  matched_batches h batches actions final.
Proof.
  intros * Run OK ps actions pool Hit. apply batch_result in Hit as [Plan Assign].
  destruct (pool_ok _ _ _ _ OK Plan) as (_ & Valid & _).
  exact (matching_attempts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run OK _ _ _ Valid Assign).
Qed.

Theorem replay_recycle : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final ->
  arena_ok h ->
  forall ps actions pool, allocate_batches E h batches = Some (ps,actions,pool) ->
  forall count, exists mid,
    assign_batches (empty_pool (map (node_at E) ps)) (firstn count batches) =
      Some (firstn count actions,mid) /\
    occupied mid = [] /\ Permutation (idle mid) (map (node_at E) ps).
Proof.
  intros * Run OK ps actions pool Hit count.
  pose proof (replay_batch_reset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run OK) as Zero.
  destruct (batch_recycle _ _ _ _ _ _ Zero Hit _ _ (eq_sym (firstn_skipn count batches)))
    as (xs & ys & mid & Split & Before & After & Empty & Perm).
  assert (Len : length xs = length (firstn count batches)).
  { pose proof (batch_shapes _ _ _ _ Before) as Shapes.
    assert (L : forall p q, Forall2 same_tickets p q -> length q = length p).
    { intros p0 q0 Rel. induction Rel;simpl;congruence. }
    now apply L. }
  exists mid. split;[|now split].
  destruct (le_dec count (length batches)) as [Le|Gt].
  - rewrite length_firstn,Nat.min_l in Len by assumption.
    assert (X : firstn count actions = xs).
    { rewrite Split,firstn_app,<- Len,firstn_all,Nat.sub_diag,app_nil_r. reflexivity. }
    now rewrite X.
  - rewrite skipn_all2 in After by lia. injection After as <- <-.
    rewrite app_nil_r in Split. subst actions. rewrite length_firstn in Len.
    assert (X : firstn count xs = xs) by (apply firstn_all2;lia). now rewrite X.
Qed.
