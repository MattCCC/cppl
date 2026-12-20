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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem peak_append_clocks : forall E t first last,
  peak_grants E t (first ++ last) =
  Nat.max (peak_grants E t first) (peak_grants E t last).
Proof.
  intros E t first last. apply Nat.le_antisymm.
  - rewrite peak_iff,Forall_app,<- !peak_iff. split;lia.
  - pose proof (le_n (peak_grants E t (first ++ last))) as Bound.
    apply peak_iff in Bound. rewrite Forall_app,<- !peak_iff in Bound. lia.
Qed.

Theorem schedule_append : forall E h t first last,
  schedule_fits E h t (first ++ last) = true <->
  schedule_fits E h t first = true /\ schedule_fits E h t last = true.
Proof.
  intros. rewrite !schedule_service,Forall_app. reflexivity.
Qed.

Theorem first_short_append : forall E h t first last,
  first_short E h t (first ++ last) =
  match first_short E h t first with
  | Some mismatch => Some mismatch
  | None => option_map (fun item => (length first + fst item,snd item)) (first_short E h t last)
  end.
Proof.
  intros E h t first last. induction first as [|k first IH].
  - cbn [app first_short length]. destruct (first_short _ _ _ last) as [[i j]|];reflexivity.
  - cbn [app first_short length]. rewrite IH.
    destruct (Nat.leb _ _);[|reflexivity].
    destruct (first_short E h t first) as [[i j]|];[reflexivity|].
    destruct (first_short E h t last) as [[i j]|];reflexivity.
Qed.

Theorem assess_append : forall E h t n first last,
  assess_clocks E h t n (first ++ last) =
  match assess_clocks E h t n first, assess_clocks E h t n last with
  | EarlierClock,_ | _,EarlierClock => EarlierClock
  | OutOfSlots i k,_ => OutOfSlots i k
  | _,OutOfSlots i k => OutOfSlots (length first + i) k
  | _,_ => ServiceCovered
  end.
Proof.
  intros. unfold assess_clocks. rewrite forallb_app,first_short_append.
  destruct (forallb _ first),(forallb _ last);
    destruct (first_short E h t first) as [[i j]|];
    destruct (first_short E h t last) as [[p q]|];reflexivity.
Qed.

Theorem checked_concat : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall first last,
    assess_replay E low under args log ids data V m p q M n a b (first ++ last) = ServiceCovered <->
    assess_replay E low under args log ids data V m p q M n a b first = ServiceCovered /\
    assess_replay E low under args log ids data V m p q M n a b last = ServiceCovered.
Proof.
  intros * Scan first last.
  destruct (observation_arena _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan) as (h & Log & _).
  rewrite !(checked_clocks E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Log),
    !assessed_ready,Forall_app,schedule_append. tauto.
Qed.

Theorem checked_permutation : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall first last, Permutation first last ->
  (assess_replay E low under args log ids data V m p q M n a b first = ServiceCovered <->
   assess_replay E low under args log ids data V m p q M n a b last = ServiceCovered).
Proof.
  intros * Scan first last Order.
  destruct (observation_arena _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan) as (h & Log & _).
  rewrite !(checked_clocks E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Log),
    !assessed_ready,!schedule_service,!Forall_forall.
  split;intros [Time Charge];split;intros k Member.
  - exact (Time k (Permutation_in k (Permutation_sym Order) Member)).
  - exact (Charge k (Permutation_in k (Permutation_sym Order) Member)).
  - exact (Time k (Permutation_in k Order Member)).
  - exact (Charge k (Permutation_in k Order Member)).
Qed.
