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
From CppL Require Import NativeKernelCopyRetries NativeKernelObservedRecovery.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Probe the unchanged constructor service. This does not impose
   any additional refusal due to arena capacity. *)
Definition source_prediction E n t :=
  probe_copy E (length (cells t)) 0 (clone_schedule t (S n)).

Theorem source_ready : forall E n t,
  source_prediction E n t = CopyFits <-> Forall (approves E) (clone_schedule t (S n)).
Proof.
  intros. unfold source_prediction. rewrite probe_ready by lia.
  rewrite schedule_length. split;[intros [_ Good];exact Good|intros Good;split;[lia|exact Good]].
Qed.

Theorem source_stops : forall E n t limit e,
  stopped_clone E t (S n) limit e ->
  exists count j, source_prediction E n t = CopyStops count j e /\
    nth_error (clone_schedule t (S n)) count = Some j /\
    count < length (cells t) /\ S n < j < limit /\
    serves_node E j = Some e.
Proof.
  intros * (paid & j & tail & Eq & Paid & Bad & Time).
  pose proof (schedule_length t (S n)) as Size.
  rewrite Eq,length_app in Size. cbn [length] in Size.
  assert (Less : length paid < length (cells t)) by lia.
  assert (Tick : nth_error (clone_schedule t (S n)) (length paid) = Some j).
  { rewrite Eq,nth_error_app2 by lia. now rewrite Nat.sub_diag. }
  pose proof (scheduled_in _ _ _ (nth_error_In _ _ Tick)) as Range.
  exists (length paid),j. split.
  - unfold source_prediction. rewrite Eq,(probe_pass E (length (cells t)) paid (j::tail) 0 ltac:(lia) Paid).
    cbn [probe_copy Nat.add]. now rewrite (proj2 (Nat.ltb_lt _ _) Less),Bad.
  - split;[exact Tick|]. split;[exact Less|]. split;[lia|exact Bad].
Qed.

Definition source_result E M n t (R : list (nat * Z)) (o : outcome state rv) :=
  match o with
  | Returned s r =>
      source_prediction E n t = CopyFits /\ copy_constructed M t n s r /\
      next s = n + 9 * length R + 2 /\ clone_calls E (S n) (next s) (length R)
  | Raised s e =>
      memory s = M /\ stopped_clone E t (S n) (next s) e /\
      exists count j, source_prediction E n t = CopyStops count j e /\
        nth_error (clone_schedule t (S n)) count = Some j /\
        count < length R /\ S n < j < next s /\ serves_node E j = Some e
  | _ => False
  end.

Theorem source_at_depth : forall E M n a t R, retry_source M a t R n ->
  forall d o, copy_local E a d (State M n) = Some o -> source_result E M n t R o.
Proof.
  intros * (Table & Bound & Rows & Fit) d o Run.
  pose proof (local_copy_at _ _ _ _ _ (measured_copy_local E M n a t R Table Bound Rows Fit)
    d o Run) as Post.
  destruct o as [s r|s e| |];try contradiction.
  - destruct Post as (Made & Calls & Time & Ready).
    split;[exact (proj2 (source_ready E n t) Ready)|]. split;[exact Made|].
    split;[|exact Calls]. rewrite Time,finish_duration,(copied_count _ _ Rows). lia.
  - destruct Post as (Keep & _ & Stop).
    split;[exact Keep|]. split;[exact Stop|].
    pose proof (source_stops _ _ _ _ _ Stop) as Failure.
    rewrite (copied_count _ _ Rows) in Failure. exact Failure.
Qed.

Theorem source_completion : forall E M n a t R, retry_source M a t R n ->
  exists o, ends (copy_local E a) (State M n) o /\ source_result E M n t R o.
Proof.
  intros * Valid. destruct Valid as (Table & Bound & Rows & Fit).
  destruct (measured_copy_local E M n a t R Table Bound Rows Fit) as (o & End & _).
  exists o. split;[exact End|]. destruct End as [d Run].
  exact (source_at_depth E M n a t R (conj Table (conj Bound (conj Rows Fit))) d o
    (Run d (le_n d))).
Qed.
