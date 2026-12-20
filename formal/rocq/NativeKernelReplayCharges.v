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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition batch_bound E h t (R D : list (nat * Z)) k (events : list allocation_action) :=
  match predict_copy E h k t with
  | CopyFits => 2 * length R <= length events <= 2 * (length R + length D)
  | CopyStops count _ _ => count < length R /\ length events = 2 * count
  end.

Theorem batch_observation : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final -> arena_ok h ->
  forall g, active h = active g -> Forall2 (batch_bound E g t R D) clocks batches.
Proof.
  intros * Run. induction Run as [s h|s depth o rest last h k clocks first mid tail final
    Done Answer Table Call More IH];intros Ok g Same.
  - constructor.
  - destruct (arithmetic_meter E im extra sc env M k a b t u (memory s) (next s) R D x y r h first mid Call Ok)
      as (Live & _ & Size & _).
    constructor.
    + destruct (arithmetic_copy_boundary E im extra sc env M k a b t u (memory s) (next s) R D x y r h first mid Call Ok Table)
        as [Ready Denied].
      unfold batch_bound. rewrite <- (proj1 (proj2 (restored_plan E g h k t a Same))).
      destruct (predict_copy E h k t) as [|count j e] eqn:Guess.
      * exact (conj (proj1 Ready eq_refl) Size).
      * exact (Denied count j e eq_refl).
    + pose proof (proj1 (arithmetic_scope E im extra sc env M k a b t u (memory s) (next s) R D x y r h first mid Call Ok)) as Scope.
      exact (IH (proj1 (proj2 (proj2 Scope))) g (eq_trans Live Same)).
Qed.

Theorem batch_index : forall E h t R D clocks batches,
  Forall2 (batch_bound E h t R D) clocks batches ->
  forall i k, nth_error clocks i = Some k ->
  exists events, nth_error batches i = Some events /\
    (predict_copy E h k t = CopyFits <-> 2 * length R <= length events) /\
    (forall count j e, predict_copy E h k t = CopyStops count j e ->
      length events = 2 * count /\ count < length R).
Proof.
  intros * Bounds. induction Bounds as [|k events ks rest One More IH];
    intros [|i] clock Found;try discriminate.
  - injection Found as <-. exists events. split;[reflexivity|].
    unfold batch_bound in One. destruct (predict_copy E h k t) as [|count j e].
    + split;[split;[lia|reflexivity]|discriminate].
    + split;[split;[discriminate|lia]|].
      intros r z err Eq. injection Eq as <- <- <-. tauto.
  - exact (IH i clock Found).
Qed.

Theorem equal_clock_failures : forall E h t R D clocks batches,
  Forall2 (batch_bound E h t R D) clocks batches ->
  forall i j k first second, nth_error clocks i = Some k -> nth_error clocks j = Some k ->
  nth_error batches i = Some first -> nth_error batches j = Some second ->
  length first < 2 * length R -> length second = length first.
Proof.
  intros * Bounds * Left Right A B Small.
  destruct (batch_index _ _ _ _ _ _ _ Bounds _ _ Left) as (xs & X & Ready & Denied).
  destruct (batch_index _ _ _ _ _ _ _ Bounds _ _ Right) as (ys & Y & _ & Later).
  rewrite A in X. rewrite B in Y. injection X as <-. injection Y as <-.
  destruct (predict_copy E h k t) as [|count request e] eqn:Pred.
  - pose proof (proj1 Ready eq_refl). lia.
  - rewrite (proj1 (Denied _ _ _ eq_refl)),(proj1 (Later _ _ _ eq_refl)). reflexivity.
Qed.
