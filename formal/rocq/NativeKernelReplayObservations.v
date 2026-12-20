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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem replay_observation : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h sc env os last clocks batches final, audit_events log = Some h ->
  replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final ->
  audit_events (log ++ List.concat batches) = Some final /\
  active final = active h /\ memory last = V /\ m <= next last /\
  forall k, n <= k ->
    observe_pair E low under args (log ++ List.concat batches) ids data (memory last) (next last)
      p q M k a b = Some (im,extra,(((R,x),l),((D,y),r),(t,u))).
Proof.
  intros * Scan * Log Run.
  pose proof (proj1 (replay_origin E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final Run)) as Attempts.
  pose proof (proj1 (replay_series_scope E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final Run
    (audited_arena _ _ Log))) as Scope.
  destruct (observed_retries E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Attempts)
    as (_ & Keep & Clock & Later).
  split.
  - unfold audit_events in *. rewrite replay_append,Log. exact (proj1 (proj2 Scope)).
  - split;[exact (no_local_blocks _ _ (proj2 (proj2 Scope)))|].
    split;[exact Keep|]. split;[exact (proj1 Clock)|]. intros k Time.
    pose proof (observation_table_clock E low under args log ids data (memory last) (next last) p q M n a b im extra R x l D y r t u
      Later k Time) as Read.
    exact (proj2 (observation_no_leak _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Read
      _ _ _ _ _ Log Scope (le_n _)) eq_refl).
Qed.

Theorem replay_at_cut : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h sc env os last clocks batches final, audit_events log = Some h ->
  replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final ->
  forall i, exists before mid,
    replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) (firstn i os) before h
      (firstn i clocks) (firstn i batches) mid /\
    replayed_attempts E im extra sc env M a b t u R D x y r p q before (skipn i os) last mid
      (skipn i clocks) (skipn i batches) final /\
    audit_events (log ++ List.concat (firstn i batches)) = Some mid /\
    active mid = active h /\ memory before = V /\ m <= next before /\
    (forall k, n <= k ->
      observe_pair E low under args (log ++ List.concat (firstn i batches)) ids data
        (memory before) (next before) p q M k a b = Some (im,extra,(((R,x),l),((D,y),r),(t,u)))).
Proof.
  intros * Scan * Log Run i.
  destruct (replay_slice E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final Run i)
    as (before & mid & Left & Right).
  exists before,mid. split;[exact Left|]. split;[exact Right|].
  exact (replay_observation E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan h sc env _ _ _ _ _ Log Left).
Qed.

Theorem replay_during : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h sc env os last clocks batches final, audit_events log = Some h ->
  replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final ->
  forall prefix suffix k, List.concat batches = prefix ++ suffix -> m <= k ->
  exists mid newer,
    audit_events (log ++ prefix) = Some mid /\
    active mid = newer ++ active h /\
    observe_pair E low under args (log ++ prefix) ids data V k p q M n a b =
      Some (im,newer ++ extra,(((R,x),l),((D,y),r),(t,u))) /\
    table_snapshot mid ids im (newer ++ extra) l R t /\
    table_snapshot mid ids im (newer ++ extra) r D u /\
    length newer <= length R + length D.
Proof.
  intros * Scan * Log Run prefix suffix k Cut Time.
  pose proof (audited_arena _ _ Log) as Ok.
  destruct (replay_series_scope E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final Run Ok) as (_ & Peak & _).
  destruct (Peak prefix suffix Cut) as (mid & local & Step & Own & Small).
  assert (Part : scoped_run h prefix mid local) by exact (conj Ok (conj Step Own)).
  destruct (observation_reserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan
    _ _ _ _ _ Log Part Time) as (newer & Same & P & Next).
  assert (Before : audit_events (log ++ prefix) = Some mid).
  { unfold audit_events in *. rewrite replay_append,Log. exact Step. }
  destruct (observed_snapshots E low under args (log ++ prefix) ids data V k p q M n a b im
    (newer ++ extra) R x l D y r t u Next _ Before) as [Left Right].
  exists mid,newer. rewrite <- (Permutation_length P).
  exact (conj Before (conj Same (conj Next (conj Left (conj Right Small))))).
Qed.
