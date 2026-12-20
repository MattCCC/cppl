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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The checks concern replay of the constructor service. A ready
   result still allows the original service to raise an exception. *)
Inductive replay_assessment :=
| InvalidHistory
| UnreadableInputs
| EarlierClock
| OutOfSlots (attempt clock : nat)
| ServiceCovered.

Definition assess_clocks E h t n clocks :=
  if forallb (Nat.leb n) clocks then
    match first_short E h t clocks with
    | None => ServiceCovered
    | Some (i,k) => OutOfSlots i k
    end
  else EarlierClock.

Definition assess_replay E low under args log ids data V m p q M n a b clocks :=
  match audit_events log with
  | None => InvalidHistory
  | Some h =>
      match observe_pair E low under args log ids data V m p q M n a b with
      | None => UnreadableInputs
      | Some (_,_,(_,_,(t,_))) => assess_clocks E h t n clocks
      end
  end.

Theorem legal_clocks : forall n clocks, forallb (Nat.leb n) clocks = true <->
  Forall (fun k => n <= k) clocks.
Proof.
  intros. rewrite forallb_forall,Forall_forall. split;intros All k Here;apply Nat.leb_le,All,Here.
Qed.

Theorem earlier_clock_iff : forall E h t n clocks,
  assess_clocks E h t n clocks = EarlierClock <-> exists k, In k clocks /\ k < n.
Proof.
  intros. unfold assess_clocks. destruct (forallb (Nat.leb n) clocks) eqn:Legal.
  - apply legal_clocks in Legal. rewrite Forall_forall in Legal.
    split.
    + destruct (first_short E h t clocks) as [[i j]|];discriminate.
    + intros (k & Member & TooSoon). specialize (Legal _ Member). lia.
  - split;[|reflexivity]. intros _.
    clear E h t. induction clocks as [|k rest IH];[discriminate|].
    cbn [forallb] in Legal. destruct (Nat.leb_spec0 n k).
    + destruct (IH Legal) as (j & Hit & Early). exists j. split;[now right|exact Early].
    + exists k. split;[now left|lia].
Qed.

Theorem assessed_ready : forall E h t n clocks, assess_clocks E h t n clocks = ServiceCovered <->
  Forall (fun k => n <= k) clocks /\ schedule_fits E h t clocks = true.
Proof.
  intros. unfold assess_clocks. rewrite <- legal_clocks,<- short_none.
  destruct (forallb (Nat.leb n) clocks);destruct (first_short E h t clocks) as [[i k]|];intuition congruence.
Qed.

Theorem assessed_short : forall E h t n clocks i k,
  assess_clocks E h t n clocks = OutOfSlots i k <->
  Forall (fun j => n <= j) clocks /\ first_short E h t clocks = Some (i,k).
Proof.
  intros. unfold assess_clocks. rewrite <- legal_clocks.
  destruct (forallb (Nat.leb n) clocks);destruct (first_short E h t clocks) as [[a b]|];intuition congruence.
Qed.

Theorem checked_clocks : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h clocks, audit_events log = Some h ->
  assess_replay E low under args log ids data V m p q M n a b clocks = assess_clocks E h t n clocks.
Proof. intros * Scan h clocks Log. unfold assess_replay. now rewrite Log,Scan. Qed.

Theorem checked_service : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall sc env clocks,
  assess_replay E low under args log ids data V m p q M n a b clocks = ServiceCovered <->
    Forall (fun k => n <= k) clocks /\ replay_available E low under args log ids data V m p q M n a b im R x l D y r t u sc env clocks.
Proof.
  intros * Scan sc env clocks.
  destruct (observation_arena _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan) as (h & Log & _).
  rewrite (checked_clocks E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ clocks Log),assessed_ready.
  split.
  - intros [Times Fit]. split;[exact Times|].
    destruct (proj1 (source_series_exists E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan h sc env clocks Log Times)
      (proj2 (short_none E h t clocks) Fit)) as (os & last & batches & final & Run & Prefix & _).
    exists extra,h,os,last,batches,final. exact (conj Log (conj Scan (conj Run Prefix))).
  - intros [Times (other & g & os & last & batches & final & Audit & Next & Run & Prefix)].
    rewrite Log in Audit. injection Audit as <-. split;[exact Times|].
    exact (proj1 (all_prefixes E im other sc env M a b t u R D x y r p q (State V m) os last h clocks batches final
      Run (audited_arena _ _ Log)) Prefix).
Qed.
