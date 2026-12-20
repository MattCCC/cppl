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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The log contains one settled replay per successful Builder response.
   A replay may itself raise when the node service refuses a request. *)
Definition success_reply (o : outcome state rv) :=
  exists returned payload, o = Returned returned (expression_success payload).

Inductive settled_series E im extra sc env M n a b t u R D x y r :
    state -> list (outcome state rv) -> arena -> list allocation_action -> arena -> Prop :=
| EmptySeries : forall s h,
    settled_series E im extra sc env M n a b t u R D x y r s [] h [] h
| MoreSettled : forall s returned payload rest h first mid tail last,
    settled_call E im extra sc env M n a b t u (memory s) (next s) R D x y r payload h first mid ->
    settled_series E im extra sc env M n a b t u R D x y r returned rest mid tail last ->
    settled_series E im extra sc env M n a b t u R D x y r s
      (Returned returned (expression_success payload)::rest) h (first ++ tail) last.

Theorem series_scope : forall E im extra sc env M n a b t u R D x y r s os h trace last,
  settled_series E im extra sc env M n a b t u R D x y r s os h trace last -> arena_ok h ->
  scoped_run h trace last [] /\ peak_limit h trace (length R + length D) /\
  serial last <= serial h + length os * (length R + length D).
Proof.
  intros * Run. induction Run as [s h|s returned payload rest h first mid tail last Call More IH];intros Ok.
  - split;[exact (conj Ok (conj eq_refl (owns_empty _ Ok)))|]. split.
    + intros [|step prefix] suffix Cut;[|discriminate].
      exists h,[]. split;[reflexivity|]. split;[exact (owns_empty _ Ok)|cbn;lia].
    + cbn [length]. lia.
  - destruct (settled_scope E im extra sc env M n a b t u (memory s) (next s) R D x y r payload
      h first mid Call Ok) as [Scoped One].
    destruct (settled_size E im extra sc env M n a b t u (memory s) (next s) R D x y r payload
      h first mid Call Ok) as (_ & _ & _ & Limit).
    destruct (IH (proj1 (proj2 (proj2 Scoped)))) as (After & Later & Bound).
    split;[exact (closed_append _ _ _ _ _ Scoped After)|].
    split;[exact (peak_append _ _ _ _ _ Scoped Limit Later)|]. cbn [length Nat.mul]. lia.
Qed.

Theorem series_cost : forall E im extra sc env M n a b t u R D x y r s os h trace last,
  settled_series E im extra sc env M n a b t u R D x y r s os h trace last -> arena_ok h ->
  length trace = 2 * (serial last - serial h) /\
  length trace <= 2 * (length os * (length R + length D)) /\
  length (issued trace) = serial last - serial h /\
  NoDup (issued trace) /\ Forall (retired last) (issued trace).
Proof.
  intros * Run Ok.
  destruct (series_scope E im extra sc env M n a b t u R D x y r s os h trace last Run Ok) as (Scoped & _ & Bound).
  destruct (scoped_retirement _ _ _ Scoped) as [Size [Gone _]].
  pose proof (proj1 (proj2 Scoped)) as Log.
  split;[exact Size|]. split;[lia|]. split.
  - rewrite (issued_seq _ _ _ Log),length_seq. pose proof (serial_exact _ _ _ Log). lia.
  - exact (conj (issued_unique _ _ _ Log) Gone).
Qed.

Theorem series_fresh : forall E im extra sc env M n a b t u R D x y r s os h trace last,
  settled_series E im extra sc env M n a b t u R D x y r s os h trace last -> arena_ok h ->
  forall after next, replay_events last after = Some next ->
    forall id, In id (issued trace) ->
      (forall addr, arena_step next (DropBlock id addr) = None) /\
      (forall fresh, In fresh (issued after) -> id < fresh).
Proof.
  intros * Run Ok after next Future id Old.
  pose proof (proj1 (series_scope E im extra sc env M n a b t u R D x y r s os h trace last Run Ok)) as Scoped.
  split.
  - exact (proj2 (proj2 (scoped_retirement _ _ _ Scoped)) id Old after next Future).
  - intros fresh InNext.
    exact (issued_separate _ _ _ _ _ (proj1 (proj2 Scoped)) Future _ _ Old InNext).
Qed.
