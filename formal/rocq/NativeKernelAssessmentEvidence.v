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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem invalid_history_iff : forall E low under args log ids data V m p q M n a b clocks,
  assess_replay E low under args log ids data V m p q M n a b clocks = InvalidHistory <-> audit_events log = None.
Proof.
  intros. unfold assess_replay,assess_clocks. destruct (audit_events log) as [h|];[|easy].
  destruct (observe_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[[im extra] [[lhs rhs] [t u]]]|];
    [|split;discriminate].
  destruct (forallb _ _);destruct (first_short E h t clocks) as [[i j]|];split;discriminate.
Qed.

Theorem unreadable_iff : forall E low under args log ids data V m p q M n a b clocks,
  assess_replay E low under args log ids data V m p q M n a b clocks = UnreadableInputs <->
    (exists h, audit_events log = Some h) /\
    observe_pair E low under args log ids data V m p q M n a b = None.
Proof.
  intros. unfold assess_replay,assess_clocks. destruct (audit_events log) as [h|].
  - destruct (observe_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[[im extra] [[lhs rhs] [t u]]]|].
    + destruct (forallb _ _);destruct (first_short E h t clocks) as [[i j]|];
        (split;[discriminate|intros [_ Eq];discriminate]).
    + split;[intros _;split;[now exists h|reflexivity]|reflexivity].
  - split;[discriminate|intros [[h Eq] _];discriminate].
Qed.

Theorem expired_assessment : forall E low under args log ids data V m p q M n a b clocks h,
  audit_events log = Some h -> expired (State V m) p \/ expired (State V m) q ->
  assess_replay E low under args log ids data V m p q M n a b clocks = UnreadableInputs.
Proof.
  intros * Log Expired. apply unreadable_iff. split;[now exists h|].
  exact (observation_expired _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Expired).
Qed.

Theorem revoked_assessment : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall id addr tail, operand_ticket ids l R t r D u id ->
  In (DropBlock id addr) tail ->
  forall later W k N j clocks g, audit_events (log ++ tail ++ later) = Some g ->
  assess_replay E low under args (log ++ tail ++ later) ids data W k p q N j a b clocks =
    UnreadableInputs.
Proof.
  intros * Scan id addr tail Ticket Drop later W k N j clocks g Log.
  apply unreadable_iff. split;[now exists g|].
  exact (revoked_input E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ Ticket Drop later W k N j).
Qed.

Theorem checked_inputs : forall E low under args log ids data V m p q M n a b clocks,
  assess_replay E low under args log ids data V m p q M n a b clocks <> InvalidHistory ->
  assess_replay E low under args log ids data V m p q M n a b clocks <> UnreadableInputs ->
  exists h im extra R x l D y r t u,
    audit_events log = Some h /\
    observe_pair E low under args log ids data V m p q M n a b =
      Some (im,extra,(((R,x),l),((D,y),r),(t,u))).
Proof.
  intros * Past Read.
  destruct (audit_events log) as [h|] eqn:Log.
  - destruct (observe_pair E low under args log ids data V m p q M n a b)
      as [[[im extra] [[[[R x] l] [[D y] r]] [t u]]]|] eqn:Scan.
    + exists h,im,extra,R,x,l,D,y,r,t,u. auto.
    + exfalso. apply Read. apply unreadable_iff. split;[now exists h|exact Scan].
  - exfalso. apply Past. now apply invalid_history_iff.
Qed.

Theorem service_witness_iff : forall E low under args log ids data V m p q M n a b clocks sc env,
  assess_replay E low under args log ids data V m p q M n a b clocks = ServiceCovered <->
  Forall (fun k => n <= k) clocks /\
  exists im R x l D y r t u, replay_available E low under args log ids data V m p q M n a b im R x l D y r t u sc env clocks.
Proof.
  intros. split.
  - intros Ready.
    destruct (checked_inputs E low under args log ids data V m p q M n a b clocks ltac:(congruence) ltac:(congruence))
      as (h & im & extra & R & x & l & D & y & r & t & u & Log & Scan).
    destruct (proj1 (checked_service E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan sc env clocks) Ready)
      as [Legal Run]. split;[exact Legal|]. now exists im,R,x,l,D,y,r,t,u.
  - intros [Legal (im & R & x & l & D & y & r & t & u & Run)].
    destruct Run as (extra & h & os & last & batches & final & Log & Scan & History & Prefix).
    apply (proj2 (checked_service E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan sc env clocks)).
    split;[exact Legal|]. exists extra,h,os,last,batches,final.
    exact (conj Log (conj Scan (conj History Prefix))).
Qed.
