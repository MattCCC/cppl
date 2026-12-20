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
From CppL Require Import NativeKernelTracePressure.
From CppL Require Import NativeKernelScopedPressure.
From CppL Require Import NativeKernelPressureSegments NativeKernelPressureAlarm NativeKernelAlarmPosition.
From CppL Require Import NativeKernelScopedAlarm.
From CppL Require Import NativeKernelPressurePool NativeKernelOwnerStorage NativeKernelImageClearance NativeKernelIdleSlots NativeKernelTicketShape NativeKernelSlotAssignment NativeKernelTicketRemoval NativeKernelPoolExecution NativeKernelPoolFeasibility.
From CppL Require Import NativeKernelScopedAssignment.
From CppL Require Import NativeKernelNodeTrace.
From CppL Require Import NativeKernelNodeNecessity.
From CppL Require Import NativeKernelRepackNodes NativeKernelPoolShortage.
From CppL Require Import NativeKernelCanonicalNodes NativeKernelTicketPressure.
From CppL Require Import NativeKernelPressureDiagnosis NativeKernelOpenInventory NativeKernelPoolGrowth.
From CppL Require Import NativeKernelNodeRows.
From CppL Require Import NativeKernelSettledNodes NativeKernelRepackPrefix.
From CppL Require Import NativeKernelBatchPressure.
From CppL Require Import NativeKernelBatchAssignment NativeKernelRepackLifetimes.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


(* Both lists reach exactly the same arena at each batch boundary. *)
Inductive matched_batches : arena -> list (list allocation_action) ->
    list (list allocation_action) -> arena -> Prop :=
| MatchEmpty : forall h, matched_batches h [] [] h
| MatchBatch : forall h original changed mid xs ys last,
    same_tickets original changed ->
    scoped_run h original mid [] -> scoped_run h changed mid [] ->
    matched_batches mid xs ys last ->
    matched_batches h (original::xs) (changed::ys) last.

Theorem matched_shapes : forall h xs ys last, matched_batches h xs ys last ->
  Forall2 same_tickets xs ys.
Proof. intros * Match. induction Match;constructor;assumption. Qed.

Theorem matched_lengths : forall h xs ys last, matched_batches h xs ys last ->
  map (@length allocation_action) xs = map (@length allocation_action) ys.
Proof.
  intros * Match. induction Match;[reflexivity|]. simpl.
  now rewrite (same_tickets_size _ _ H),IHMatch.
Qed.

Theorem matched_peaks : forall h xs ys last, matched_batches h xs ys last ->
  map (high_water 0) xs = map (high_water 0) ys.
Proof.
  intros * Match. induction Match;[reflexivity|]. simpl.
  now rewrite (proj2 (same_tickets_pressure _ _ H 0)),IHMatch.
Qed.

Theorem matched_issued : forall h xs ys last, matched_batches h xs ys last ->
  map issued xs = map issued ys.
Proof.
  intros * Match. induction Match;[reflexivity|]. simpl.
  now rewrite (same_tickets_issued _ _ H),IHMatch.
Qed.

Theorem matched_reset : forall h xs ys last, matched_batches h xs ys last ->
  reset_batches xs /\ reset_batches ys.
Proof.
  intros * Match. induction Match.
  - split;constructor.
  - destruct IHMatch as [L R]. split;constructor;try assumption;eapply closed_load;eassumption.
Qed.

Theorem matched_replay : forall h xs ys last, matched_batches h xs ys last ->
  replay_events h (List.concat xs) = Some last /\ replay_events h (List.concat ys) = Some last.
Proof.
  intros * Match. induction Match;[now split|]. cbn [List.concat].
  rewrite !replay_append,(proj1 (proj2 H0)),(proj1 (proj2 H1)). exact IHMatch.
Qed.

Theorem matched_cut : forall h xs ys last, matched_batches h xs ys last ->
  forall count, exists mid,
    matched_batches h (firstn count xs) (firstn count ys) mid /\
    matched_batches mid (skipn count xs) (skipn count ys) last.
Proof.
  intros * Match. induction Match;intros [|count].
  - exists h. split;constructor.
  - exists h. split;constructor.
  - exists h. split;[constructor|]. econstructor;eassumption.
  - destruct (IHMatch count) as (cut & A & B).
    exists cut. split;[econstructor;eassumption|assumption].
Qed.

Theorem matched_history : forall h xs ys last, matched_batches h xs ys last ->
  forall log, audit_events log = Some h -> forall count,
  audit_events (log ++ List.concat (firstn count xs)) =
  audit_events (log ++ List.concat (firstn count ys)).
Proof.
  intros * Match log Log count. destruct (matched_cut _ _ _ _ Match count) as (mid & Part & _).
  destruct (matched_replay _ _ _ _ Part) as [A B]. unfold audit_events in *.
  now rewrite !replay_append,Log,A,B.
Qed.
