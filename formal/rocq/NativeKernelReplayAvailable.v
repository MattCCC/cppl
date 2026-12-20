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
From CppL Require Import NativeKernelSourcePrefixes.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition replay_available E low under args log ids data V m p q M n a b im R x l D y r t u sc env clocks :=
  exists extra h os last batches final,
    audit_events log = Some h /\
    observe_pair E low under args log ids data V m p q M n a b =
      Some (im,extra,(((R,x),l),((D,y),r),(t,u))) /\
    replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final /\
    source_prefixes E M a t h clocks batches.

Theorem service_after_events : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall tail g k sc env clocks, audit_events (log ++ tail) = Some g ->
  m <= k -> Forall (fun i => n <= i) clocks ->
  (replay_available E low under args (log ++ tail) ids data V k p q M n a b im R x l D y r t u sc env clocks <->
   Forall (keeps ids) tail /\ schedule_fits E g t clocks = true).
Proof.
  intros * Scan * Log Time Times.
  pose proof (observation_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan _ _ _ Log Time) as Kept.
  split.
  - intros (other & h & os & last & batches & final & Audit & Next & Run & Prefix).
    rewrite Log in Audit. injection Audit as <-.
    split;[apply (proj2 Kept);now exists other|].
    exact (proj1 (all_prefixes E im other sc env M a b t u R D x y r p q (State V k) os last g clocks batches final
      Run (audited_arena _ _ Log)) Prefix).
  - intros [Live Ready]. destruct (proj1 Kept Live) as (other & Next).
    destruct (proj1 (source_series_exists E low under args (log ++ tail) ids data V k p q M n a b im other R x l D y r t u
      Next g sc env clocks Log Times) (proj2 (short_none E g t clocks) Ready))
      as (os & last & batches & final & Run & Prefix & _).
    exists other,g,os,last,batches,final. exact (conj Log (conj Next (conj Run Prefix))).
Qed.

Theorem service_after_release : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h tail g k sc env clocks, audit_events log = Some h ->
  replay_events h tail = Some g -> serial g = serial h -> m <= k ->
  Forall (fun i => n <= i) clocks -> schedule_fits E h t clocks = true ->
  (replay_available E low under args (log ++ tail) ids data V k p q M n a b im R x l D y r t u sc env clocks <->
   Forall (keeps ids) tail).
Proof.
  intros * Scan * Log Run Same Later Times Fits.
  assert (After : audit_events (log ++ tail) = Some g).
  { unfold audit_events in *. now rewrite replay_append,Log. }
  rewrite (service_after_events E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan tail g k sc env clocks After Later Times).
  split;[apply proj1|]. intros Keep.
  exact (conj Keep (release_plan _ _ _ _ _ _ (audited_arena _ _ Log) Run Same Fits)).
Qed.

Theorem revoked_service : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall id addr tail, operand_ticket ids l R t r D u id ->
  In (DropBlock id addr) tail ->
  forall later W k N j sc env clocks,
  ~ replay_available E low under args (log ++ tail ++ later) ids data W k p q N j a b im R x l D y r t u sc env clocks.
Proof.
  intros * Scan id addr tail Ticket Drop later W k N j sc env clocks
    (other & h & os & last & batches & final & _ & Next & _).
  rewrite (revoked_input E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ Ticket Drop later W k N j) in Next.
  discriminate.
Qed.
