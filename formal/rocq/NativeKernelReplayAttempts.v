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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The caller's actual outcome advances its state. Each independent
   replay also records its own chosen table clock and exact event list. *)
Inductive replayed_attempts E im extra sc env M a b t u R D x y r p q :
    state -> list (outcome state rv) -> state ->
    arena -> list nat -> list (list allocation_action) -> arena -> Prop :=
| NoAttemptsLeft : forall s h,
    replayed_attempts E im extra sc env M a b t u R D x y r p q s [] s h [] [] h
| ReplayAttempt : forall s depth o rest last h k clocks first mid tail final,
    builder_subtract E (RLoc p) (RLoc q) depth s = Some o ->
    conforms E R D x y o ->
    retry_source M a t R k ->
    arithmetic_replay E im extra sc env M k a b t u (memory s) (next s) R D x y r h first mid ->
    replayed_attempts E im extra sc env M a b t u R D x y r p q
      (exit_state s o) rest last mid clocks tail final ->
    replayed_attempts E im extra sc env M a b t u R D x y r p q
      s (o::rest) last h (k::clocks) (first::tail) final.

Theorem replay_origin : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final ->
  attempts E (RLoc p) (RLoc q) s os last /\ Forall (conforms E R D x y) os /\
  length clocks = length os /\ length batches = length os.
Proof.
  intros * Run. induction Run as [s h|s depth o rest last h k clocks first mid tail final
    Done Answer Table Call More IH].
  - repeat split;constructor.
  - destruct IH as (Attempts & All & Clocks & Size).
    split;[exact (NextAttempt _ _ _ _ _ _ _ _ Done Attempts)|].
    split;[constructor;assumption|]. cbn [length]. now rewrite Clocks,Size.
Qed.

Theorem replay_series_scope : forall E im extra sc env M a b t u R D x y r p q s os last h clocks batches final,
  replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final -> arena_ok h ->
  scoped_run h (List.concat batches) final [] /\
  peak_limit h (List.concat batches) (length R + length D) /\
  serial final <= serial h + length os * (length R + length D) /\
  Forall (fun batch => length batch <= 2 * (length R + length D)) batches.
Proof.
  intros * Run. induction Run as [s h|s depth o rest last h k clocks first mid tail final
    Done Answer Table Call More IH];intros Ok.
  - split;[exact (conj Ok (conj eq_refl (owns_empty _ Ok)))|]. split.
    + intros [|step prefix] suffix Cut;[|discriminate].
      exists h,[]. split;[reflexivity|]. split;[exact (owns_empty _ Ok)|cbn;lia].
    + split;[cbn;lia|constructor].
  - destruct (arithmetic_scope E im extra sc env M k a b t u (memory s) (next s) R D x y r h first mid Call Ok)
      as (Scoped & One & _).
    destruct (arithmetic_meter E im extra sc env M k a b t u (memory s) (next s) R D x y r h first mid Call Ok)
      as (_ & _ & Size & Limit).
    destruct (IH (proj1 (proj2 (proj2 Scoped)))) as (After & Later & Bound & Each).
    split;[exact (closed_append _ _ _ _ _ Scoped After)|].
    split;[exact (peak_append _ _ _ _ _ Scoped Limit Later)|].
    split;[cbn [length Nat.mul];lia|constructor;assumption].
Qed.
