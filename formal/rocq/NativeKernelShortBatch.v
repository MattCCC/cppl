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
From CppL Require Import NativeKernelSourcePrefixes.
From CppL Require Import NativeKernelFirstShort.
From CppL Require Import NativeKernelReplayTotal.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem replay_fit_iff : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final -> arena_ok h ->
  (first_short E h t clocks = None <-> source_prefixes E M a t h clocks batches).
Proof.
  intros * Run Ok. rewrite short_none. symmetry. exact (all_prefixes E im extra sc env M a b t u R D x y r p q s os last h clocks batches final Run Ok).
Qed.

Theorem short_batch : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final -> arena_ok h ->
  forall i k, first_short E h t clocks = Some (i,k) ->
  source_prefixes E M a t h (firstn i clocks) (firstn i batches) /\
  ~ source_prefixes E M a t h (firstn (S i) clocks) (firstn (S i) batches) /\
  exists events j, nth_error batches i = Some events /\
    length events = 2 * clone_slots E h t /\
    nth_error (clone_schedule t (S k)) (clone_slots E h t) = Some j /\
    serves_node E j = None /\ serves_node (copy_service E h k t) j = Some AllocationFailure.
Proof.
  intros * Run Ok i k Short.
  destruct (first_short_exact _ _ _ _ _ _ Short) as (j & Hit & Fit & Tick & Grant & Deny & Price).
  destruct (replay_slice E im extra sc env M a b t u R D x y r p q s os last h clocks batches final Run i) as (s0 & h0 & Before & _).
  destruct (replay_slice E im extra sc env M a b t u R D x y r p q s os last h clocks batches final Run (S i)) as (s1 & h1 & Through & _).
  split;[exact (proj2 (all_prefixes E im extra sc env M a b t u R D x y r p q _ _ _ _ _ _ _ Before Ok) Fit)|].
  split.
  - intros Backed.
    pose proof (proj1 (all_prefixes E im extra sc env M a b t u R D x y r p q _ _ _ _ _ _ _ Through Ok) Backed) as Full.
    rewrite (NativeKernelLinear.firstn_snoc _ _ _ _ Hit),schedule_service,Forall_app in Full.
    destruct Full as [_ All]. apply Forall_cons_iff in All as [Same _].
    exact (proj2 (proj2 (proj1 (short_some E h t clocks i k) Short)) Same).
  - pose proof (batch_observation E im extra sc env M a b t u R D x y r p q s os last h clocks batches final Run Ok h eq_refl) as Prices.
    destruct (batch_index E h t R D clocks batches Prices i k Hit)
      as (events & At & _ & Failed).
    exists events,j. split;[exact At|]. split;[exact (proj1 (Failed _ _ _ Price))|].
    exact (conj Tick (conj Grant Deny)).
Qed.

Theorem source_series_exists : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h sc env clocks, audit_events log = Some h -> Forall (fun k => n <= k) clocks ->
  (first_short E h t clocks = None <->
   exists os last batches final,
     replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final /\
     source_prefixes E M a t h clocks batches /\
     audit_events (log ++ List.concat batches) = Some final /\
     active final = active h /\ memory last = V /\
     Forall (conforms E R D x y) os).
Proof.
  intros * Scan * Log Times. split.
  - intros Fit.
    destruct (replay_total E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan h sc env clocks Log Times)
      as (os & last & batches & final & Run & All & _ & _ & After & Live & Keep & _).
    exists os,last,batches,final.
    pose proof (proj1 (replay_fit_iff E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final Run (audited_arena _ _ Log)) Fit)
      as Ready.
    exact (conj Run (conj Ready (conj After (conj Live (conj Keep All))))).
  - intros (os & last & batches & final & Run & Ready & _).
    exact (proj2 (replay_fit_iff E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final Run (audited_arena _ _ Log)) Ready).
Qed.
