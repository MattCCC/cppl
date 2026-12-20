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

Theorem checked_shortfall : forall E low under args log ids data V m p q M n a b clocks i k,
  assess_replay E low under args log ids data V m p q M n a b clocks = OutOfSlots i k <->
  exists h im extra R x l D y r t u j,
    audit_events log = Some h /\
    observe_pair E low under args log ids data V m p q M n a b =
      Some (im,extra,(((R,x),l),((D,y),r),(t,u))) /\
    Forall (fun clock => n <= clock) clocks /\
    nth_error clocks i = Some k /\ schedule_fits E h t (firstn i clocks) = true /\
    nth_error (clone_schedule t (S k)) (clone_slots E h t) = Some j /\
    predict_copy E h k t = CopyStops (clone_slots E h t) j AllocationFailure /\
    serves_node E j = None.
Proof.
  intros *;split.
  - intros Short.
    destruct (checked_inputs E low under args log ids data V m p q M n a b clocks ltac:(congruence) ltac:(congruence))
      as (h & im & extra & R & x & l & D & y & r & t & u & Log & Scan).
    rewrite (checked_clocks E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Log) in Short.
    apply assessed_short in Short as [Times Found].
    destruct (first_short_exact _ _ _ _ _ _ Found) as (j & Hit & Fit & Tick & Grant & _ & Price).
    exists h,im,extra,R,x,l,D,y,r,t,u,j.
    exact (conj Log (conj Scan (conj Times (conj Hit (conj Fit (conj Tick (conj Price Grant))))))).
  - intros (h & im & extra & R & x & l & D & y & r & t & u & j & Log & Scan &
      Times & Hit & Fit & Tick & Price & Grant).
    rewrite (checked_clocks E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Log),assessed_short,short_some.
    split;[exact Times|]. split;[exact Hit|]. split;[exact Fit|].
    unfold same_decision. intros Same. rewrite Same in Price.
    destruct (first_source_refusal _ _ _ _ _ _ Price) as (_ & Refused & _).
    congruence.
Qed.

Theorem checked_clock_error : forall E low under args log ids data V m p q M n a b clocks,
  assess_replay E low under args log ids data V m p q M n a b clocks = EarlierClock <->
  (exists k, In k clocks /\ k < n) /\
  (exists im extra decoded, observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,decoded)).
Proof.
  intros. split.
  - intros Early.
    destruct (checked_inputs E low under args log ids data V m p q M n a b clocks ltac:(congruence) ltac:(congruence))
      as (h & im & extra & R & x & l & D & y & r & t & u & Log & Scan).
    rewrite (checked_clocks E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Log),earlier_clock_iff in Early.
    split;[exact Early|]. exists im,extra,(((R,x),l),((D,y),r),(t,u)). exact Scan.
  - intros [Bad (im & extra & decoded & Scan)].
    destruct (observation_arena _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan) as (h & Log & _).
    destruct decoded as [[[[R x] l] [[D y] r]] [t u]].
    rewrite (checked_clocks E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Log),earlier_clock_iff. exact Bad.
Qed.

Theorem checked_missing_block : forall E low under args log ids data V m p q M n a b clocks i k,
  assess_replay E low under args log ids data V m p q M n a b clocks = OutOfSlots i k ->
  exists h im extra R x l D y r t u, audit_events log = Some h /\
    observe_pair E low under args log ids data V m p q M n a b =
      Some (im,extra,(((R,x),l),((D,y),r),(t,u))) /\
    nth_error clocks i = Some k /\ ~ same_decision E h k t /\
    (exists ps full, length ps = clone_slots E h t /\ physical E (inventory h) ps /\
      replay_events h (grant_nodes E (serial h) ps) = Some full /\
      forall p, room_for E (inventory full) p <> true) /\
    ~ exists ps full, length ps = S (clone_slots E h t) /\ Forall (appropriate E) ps /\
      replay_events h (grant_nodes E (serial h) ps) = Some full.
Proof.
  intros * Short.
  destruct (checked_inputs E low under args log ids data V m p q M n a b clocks ltac:(congruence) ltac:(congruence))
    as (h & im & extra & R & x & l & D & y & r & t & u & Log & Scan).
  rewrite (checked_clocks E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Log),assessed_short,short_some in Short.
  destruct Short as (_ & Hit & _ & Bad). exists h,im,extra,R,x,l,D,y,r,t,u.
  split;[exact Log|]. split;[exact Scan|]. split;[exact Hit|]. split;[exact Bad|].
  exact (unrepresentable_grant E h k t (audited_arena _ _ Log) Bad).
Qed.
