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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem replay_accounting : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final -> arena_ok h ->
  active final = active h /\
  length (List.concat batches) = 2 * (serial final - serial h) /\
  issued (List.concat batches) = seq (serial h) (serial final - serial h) /\
  Forall (retired final) (issued (List.concat batches)) /\
  length (List.concat batches) <= 2 * (length os * (length R + length D)).
Proof.
  intros * Run Ok.
  destruct (replay_series_scope E im extra sc env M a b t u R D x y r p q s os last h clocks batches final Run Ok) as (Scope & _ & Budget & _).
  destruct (scoped_retirement _ _ _ Scope) as (Size & Retired & _).
  pose proof (proj1 (proj2 Scope)) as Log.
  pose proof (serial_exact _ _ _ Log) as Clock.
  split;[exact (no_local_blocks _ _ (proj2 (proj2 Scope)))|].
  split;[exact Size|]. split.
  - rewrite (issued_seq _ _ _ Log). f_equal. lia.
  - split;[exact Retired|lia].
Qed.

Theorem batch_cut : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final -> arena_ok h ->
  forall i, exists mid,
    scoped_run h (List.concat (firstn i batches)) mid [] /\
    scoped_run mid (List.concat (skipn i batches)) final [] /\
    active mid = active h /\
    serial mid = serial h + length (issued (List.concat (firstn i batches))) /\
    serial mid <= serial h + i * (length R + length D).
Proof.
  intros * Run Ok i.
  destruct (replay_slice E im extra sc env M a b t u R D x y r p q s os last h clocks batches final Run i) as (before & mid & Left & Right).
  destruct (replay_series_scope E im extra sc env M a b t u R D x y r p q s (firstn i os) before h
    (firstn i clocks) (firstn i batches) mid Left Ok) as (Start & _ & Bound & _).
  pose proof (proj1 (replay_series_scope E im extra sc env M a b t u R D x y r p q before (skipn i os) last mid
    (skipn i clocks) (skipn i batches) final Right (proj1 (proj2 (proj2 Start))))) as End.
  exists mid. split;[exact Start|]. split;[exact End|].
  split;[exact (no_local_blocks _ _ (proj2 (proj2 Start)))|]. split.
  - rewrite (issued_seq _ _ _ (proj1 (proj2 Start))),length_seq.
    exact (serial_exact _ _ _ (proj1 (proj2 Start))).
  - eapply Nat.le_trans;[exact Bound|].
    apply Nat.add_le_mono_l,Nat.mul_le_mono_r. rewrite length_firstn. lia.
Qed.

Theorem stale_across_cut : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final -> arena_ok h ->
  forall i id, In id (issued (List.concat (firstn i batches))) ->
  (forall fresh, In fresh (issued (List.concat (skipn i batches))) -> id < fresh) /\
  (forall prefix suffix, List.concat (skipn i batches) = prefix ++ suffix ->
    forall mid, replay_events h (List.concat (firstn i batches) ++ prefix) = Some mid ->
    forall addr, arena_step mid (DropBlock id addr) = None).
Proof.
  intros * Run Ok i id Old.
  destruct (batch_cut E im extra sc env M a b t u R D x y r p q s os last h clocks batches final Run Ok i) as (cut & Left & Right & _).
  split.
  - intros fresh InNext. exact (issued_separate _ _ _ _ _
      (proj1 (proj2 Left)) (proj1 (proj2 Right)) _ _ Old InNext).
  - intros prefix suffix Eq mid Log. rewrite replay_append,(proj1 (proj2 Left)) in Log.
    exact (proj2 (proj2 (scoped_retirement _ _ _ Left)) id Old prefix mid Log).
Qed.
