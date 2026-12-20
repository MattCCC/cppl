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

Theorem replay_slice : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final ->
  forall i, exists state_at_cut arena_at_cut,
    replayed_attempts E im extra sc env M a b t u R D x y r p q s (firstn i os) state_at_cut h
      (firstn i clocks) (firstn i batches) arena_at_cut /\
    replayed_attempts E im extra sc env M a b t u R D x y r p q state_at_cut (skipn i os) last arena_at_cut
      (skipn i clocks) (skipn i batches) final.
Proof.
  intros * Run. induction Run as [s h|s depth o rest last h k clocks first mid tail final
    Done Answer Table Call More IH];intros [|i].
  - exists s,h. split;constructor.
  - exists s,h. split;constructor.
  - exists s,h. split;[constructor|].
    exact (ReplayAttempt E im extra sc env M a b t u R D x y r p q s depth o rest last h k clocks first mid tail final
      Done Answer Table Call More).
  - destruct (IH i) as (cut & g & Before & After).
    exists cut,g. split;[|exact After].
    exact (ReplayAttempt E im extra sc env M a b t u R D x y r p q s depth o (firstn i rest) cut
      h k (firstn i clocks) first mid (firstn i tail) g Done Answer Table Call Before).
Qed.

Theorem replay_join : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final ->
  forall rest ending times tail g,
    replayed_attempts E im extra sc env M a b t u R D x y r p q last rest ending final times tail g ->
    replayed_attempts E im extra sc env M a b t u R D x y r p q s (os ++ rest) ending h (clocks ++ times) (batches ++ tail) g.
Proof.
  intros * Run. induction Run as [s h|s depth o os last h k clocks first mid batches final
    Done Answer Table Call More IH];intros rest ending times tail g Later.
  - exact Later.
  - exact (ReplayAttempt E im extra sc env M a b t u R D x y r p q s depth o (os ++ rest) ending
      h k (clocks ++ times) first mid (batches ++ tail) g Done Answer Table Call
      (IH rest ending times tail g Later)).
Qed.

Theorem replay_at_index : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final ->
  forall i o, nth_error os i = Some o ->
  exists before after depth k events initial result,
    nth_error clocks i = Some k /\ nth_error batches i = Some events /\
    replayed_attempts E im extra sc env M a b t u R D x y r p q s (firstn i os) before h
      (firstn i clocks) (firstn i batches) initial /\
    builder_subtract E (RLoc p) (RLoc q) depth before = Some o /\
    after = exit_state before o /\ conforms E R D x y o /\ retry_source M a t R k /\
    arithmetic_replay E im extra sc env M k a b t u (memory before) (next before) R D x y r
      initial events result /\
    replayed_attempts E im extra sc env M a b t u R D x y r p q after (skipn (S i) os) last result
      (skipn (S i) clocks) (skipn (S i) batches) final.
Proof.
  intros * Run. induction Run as [s h|s depth o rest last h k clocks first mid tail final
    Done Answer Table Call More IH];intros [|i] out At;try discriminate.
  - injection At as <-. exists s,(exit_state s o),depth,k,first,h,mid.
    split;[reflexivity|]. split;[reflexivity|]. split;[constructor|].
    exact (conj Done (conj eq_refl (conj Answer (conj Table (conj Call More))))).
  - destruct (IH i out At) as (before & after & d & j & events & initial & result &
      Clock & Batch & Earlier & Later).
    exists before,after,d,j,events,initial,result.
    split;[exact Clock|]. split;[exact Batch|]. split;[|exact Later].
    exact (ReplayAttempt E im extra sc env M a b t u R D x y r p q s depth o (firstn i rest) before
      h k (firstn i clocks) first mid (firstn i tail) initial Done Answer Table Call Earlier).
Qed.
