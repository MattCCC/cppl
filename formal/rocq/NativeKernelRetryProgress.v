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
From CppL Require Import NativeKernelCopyRetries.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* A finite service outage is a different condition from insufficient
   space. The clock moves forward on exceptions, even when no node fits. *)
Definition available_after E cutoff := forall j, cutoff <= j -> approves E j.

Theorem ready_after : forall E h t cutoff,
  space_for E (inventory h) (length (cells t)) ->
  available_after E cutoff -> forall n, cutoff <= n ->
  predict_copy E h n t = CopyFits.
Proof.
  intros * Space Service n Time. apply predict_ready. split;[exact Space|].
  apply Forall_forall. intros j Tick. pose proof (scheduled_in _ _ _ Tick).
  apply Service. lia.
Qed.

Theorem retry_choice : forall E h M a t R n,
  arena_ok h -> retry_source M a t R n ->
  (exists d s r, planned_local E h n t a d (State M n) = Some (Returned s r)) \/
  (exists d s e, failed_copy E h M a t n d s e /\ n + 2 <= next s /\
    retry_source M a t R (next s)).
Proof.
  intros * Ok Source.
  destruct Source as (Tree & Bound & Rows & Fit).
  destruct (predict_copy E h n t) as [|k j err] eqn:Pred.
  - left. exact (proj1 (predict_return_iff E h M n a t R Ok Tree Bound Rows Fit) Pred).
  - right. destruct (proj1 (predict_raise_iff E h M n a t R Ok Tree Bound Rows Fit err)
      (ex_intro _ k (ex_intro _ j Pred))) as (d & s & Run).
    destruct (retry_step E h M a t R n d s err Ok
      (conj Tree (conj Bound (conj Rows Fit))) Run) as (_ & _ & Next & _ & i & clock & _ & _ & Time).
    exists d,s,err. split;[exact Run|]. split;[lia|exact Next].
Qed.

Definition succeeds_from E h M a t n :=
  exists d s r, planned_local E h n t a d (State M n) = Some (Returned s r).

Theorem retry_eventual : forall E h M a t R cutoff,
  arena_ok h -> space_for E (inventory h) (length (cells t)) ->
  available_after E cutoff -> forall budget n, retry_source M a t R n ->
  cutoff <= n + 2 * budget ->
  exists tries last, copy_failures E h M a t n tries last /\
    length tries <= budget /\ succeeds_from E h M a t last.
Proof.
  intros * Ok Space Service budget. induction budget as [|budget IH];intros n Source Time.
  - exists [],n. split;[constructor|]. split;[cbn;lia|].
    destruct Source as (Tree & Bound & Rows & Fit).
    exact (proj1 (predict_return_iff E h M n a t R Ok Tree Bound Rows Fit)
      (ready_after E h t cutoff Space Service n ltac:(lia))).
  - destruct (retry_choice E h M a t R n Ok Source) as [Pass|(d & s & e & Run & Clock & Next)].
    + exists [],n. split;[constructor|]. split;[cbn;lia|exact Pass].
    + destruct (IH (next s) Next ltac:(lia)) as (tries & last & More & Limit & Pass).
      exists ((d,s,e)::tries),last. split;[constructor;assumption|].
      split;[cbn [length];lia|exact Pass].
Qed.

Theorem no_capacity_return : forall E h M a t R n,
  arena_ok h -> ~ space_for E (inventory h) (length (cells t)) ->
  retry_source M a t R n -> ~ succeeds_from E h M a t n.
Proof.
  intros * Ok Short (Tree & Bound & Rows & Fit) Pass.
  pose proof (proj2 (predict_return_iff E h M n a t R Ok Tree Bound Rows Fit) Pass) as Fits.
  exact (Short (proj1 (proj1 (predict_ready E h n t) Fits))).
Qed.

Theorem retry_exhausted : forall E h M a t R,
  arena_ok h -> ~ space_for E (inventory h) (length (cells t)) ->
  forall count n, retry_source M a t R n ->
  exists tries last, copy_failures E h M a t n tries last /\ length tries = count /\
    ~ succeeds_from E h M a t last.
Proof.
  intros * Ok Short count. induction count as [|count IH];intros n Source.
  - exists [],n. split;[constructor|]. split;[reflexivity|].
    exact (no_capacity_return E h M a t R n Ok Short Source).
  - destruct (retry_choice E h M a t R n Ok Source) as [Pass|(d & s & e & Run & Clock & Next)].
    + exfalso. exact (no_capacity_return E h M a t R n Ok Short Source Pass).
    + destruct (IH (next s) Next) as (tries & last & More & Size & Fail).
      exists ((d,s,e)::tries),last. split;[constructor;assumption|].
      split;[cbn [length];now rewrite Size|exact Fail].
Qed.
