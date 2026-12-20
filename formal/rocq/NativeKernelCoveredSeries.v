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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem covered_attempts : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h sc env clocks os last, audit_events log = Some h ->
  assess_replay E low under args log ids data V m p q M n a b clocks = ServiceCovered ->
  (attempts E (RLoc p) (RLoc q) (State V m) os last /\ length os = length clocks <->
   exists batches final, replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final /\
     source_prefixes E M a t h clocks batches).
Proof.
  intros * Scan * Log Covered.
  rewrite (checked_clocks E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Log),assessed_ready in Covered.
  destruct Covered as [Times Ready]. split.
  - intros [Attempts Size].
    destruct (proj1 (replay_complete E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan h sc env os last clocks
      Log (eq_sym Size) Times) Attempts) as (batches & final & Run).
    exists batches,final. split;[exact Run|].
    exact (proj2 (all_prefixes E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final Run (audited_arena _ _ Log)) Ready).
  - intros (batches & final & Run & _).
    destruct (replay_origin E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final Run) as (Actual & _ & Size & _).
    exact (conj Actual (eq_sym Size)).
Qed.

Theorem covered_total : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h sc env clocks, audit_events log = Some h ->
  assess_replay E low under args log ids data V m p q M n a b clocks = ServiceCovered ->
  exists os last batches final,
    replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final /\
    source_prefixes E M a t h clocks batches /\
    length os = length clocks /\ memory last = V /\ active final = active h /\
    audit_events (log ++ List.concat batches) = Some final /\
    ~ In Undefined os /\ ~ In Terminated os /\
    (forall s result, In (Returned s result) os -> result = predict_answer R D x y) /\
    (forall s e, In (Raised s e) os -> only_allocation e /\ served E e).
Proof.
  intros * Scan * Log Covered.
  destruct (observed_count (length clocks) E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan)
    as (os & last & Actual & Size).
  destruct (proj1 (covered_attempts E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan h sc env clocks os last Log Covered)
    (conj Actual Size)) as (batches & final & Run & Prefix).
  destruct (replay_observation E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ _ _ _ _ _ Log Run)
    as (After & Live & Keep & _).
  exists os,last,batches,final. split;[exact Run|]. split;[exact Prefix|]. split;[exact Size|].
  split;[exact Keep|]. split;[exact Live|]. split;[exact After|].
  exact (replay_defined E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final Run).
Qed.

Theorem covered_unique : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall clocks, assess_replay E low under args log ids data V m p q M n a b clocks = ServiceCovered ->
  exists os last, attempts E (RLoc p) (RLoc q) (State V m) os last /\ length os = length clocks /\
    forall h sc env others finish batches final, audit_events log = Some h ->
      replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) others finish h clocks batches final ->
      source_prefixes E M a t h clocks batches /\ others = os /\ finish = last.
Proof.
  intros * Scan clocks Covered.
  destruct (observed_count (length clocks) E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as (os & last & Actual & Size).
  exists os,last. split;[exact Actual|]. split;[exact Size|].
  intros * Log Run.
  rewrite (checked_clocks E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Log),assessed_ready in Covered.
  destruct (replay_origin E im extra sc env M a b t u R D x y r p q (State V m) others finish h clocks batches final Run) as (Other & _ & Count & _).
  split.
  - exact (proj2 (all_prefixes E im extra sc env M a b t u R D x y r p q (State V m) others finish h clocks batches final
      Run (audited_arena _ _ Log)) (proj2 Covered)).
  - exact (attempts_unique _ _ _ _ _ _ Actual _ _ Other ltac:(lia)).
Qed.
