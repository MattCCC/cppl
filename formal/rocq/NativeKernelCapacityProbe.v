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
From CppL Require Import NativeKernelSourcePrediction.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition charge_of size answer :=
  match answer with
  | CopyFits => size
  | CopyStops paid _ _ => paid
  end.

(* The clock at the first unplaceable request is the only one at
   which the placement policy can change the first refusal. *)
Definition cap_answer slots (ticks : list nat) answer :=
  if Nat.ltb (charge_of (length ticks) answer) slots then answer
  else match nth_error ticks slots with
  | Some j => CopyStops slots j AllocationFailure
  | None => answer
  end.

Lemma full_probe : forall E ticks used room, room = used + length ticks ->
  match probe_copy E room used ticks with
  | CopyFits => Forall (approves E) ticks
  | CopyStops count j e =>
      exists paid tail, ticks = paid ++ j::tail /\
        count = used + length paid /\ Forall (approves E) paid /\ serves_node E j = Some e
  end.
Proof.
  intros E ticks. induction ticks as [|j rest IH];intros used room Size.
  - constructor.
  - cbn [length] in Size. cbn [probe_copy].
    rewrite (proj2 (Nat.ltb_lt used room) ltac:(lia)).
    destruct (serves_node E j) as [e|] eqn:One.
    + exists [],rest. split;[reflexivity|]. split;[cbn;lia|]. split;[constructor|exact One].
    + specialize (IH (S used) room ltac:(lia)).
      destruct (probe_copy E room (S used) rest) as [|count k err].
      * constructor;[exact One|exact IH].
      * destruct IH as (paid & tail & -> & Count & All & Last).
        exists (j::paid),tail. split;[reflexivity|]. split;[cbn;lia|].
        split;[constructor;[exact One|exact All]|exact Last].
Qed.

Lemma probe_at_capacity : forall E slots ticks j,
  nth_error ticks slots = Some j ->
  Forall (approves E) (firstn slots ticks) ->
  probe_copy E slots 0 ticks = CopyStops slots j AllocationFailure.
Proof.
  intros * Tick Paid.
  destruct (nth_error_split _ _ Tick) as (left & right & Eq & Size).
  subst slots ticks. rewrite firstn_app in Paid.
  rewrite firstn_all,Nat.sub_diag in Paid. cbn [firstn] in Paid. rewrite app_nil_r in Paid.
  rewrite (probe_pass E (length left) left (j::right) 0 (le_n _) Paid).
  cbn [Nat.add probe_copy]. now rewrite Nat.ltb_irrefl.
Qed.

Lemma approvals_prefix : forall E ticks k,
  Forall (approves E) ticks -> Forall (approves E) (firstn k ticks).
Proof.
  intros * Paid. apply Forall_forall. intros j Member.
  exact (proj1 (Forall_forall _ _) Paid j (in_firstn _ _ _ _ Member)).
Qed.

Theorem capacity_probe : forall E ticks slots, slots <= length ticks ->
  probe_copy E slots 0 ticks =
    cap_answer slots ticks (probe_copy E (length ticks) 0 ticks).
Proof.
  intros * Size.
  pose proof (full_probe E ticks 0 (length ticks) eq_refl) as Full.
  unfold cap_answer. destruct (probe_copy E (length ticks) 0 ticks) as [|count j e] eqn:Decision.
  - cbn [charge_of]. rewrite (proj2 (Nat.ltb_ge _ _) Size).
    destruct (nth_error ticks slots) as [i|] eqn:At.
    + exact (probe_at_capacity E _ _ _ At (approvals_prefix E _ _ Full)).
    + apply nth_error_None in At. replace slots with (length ticks) by lia. exact Decision.
  - destruct Full as (paid & tail & Eq & Count & Good & Denied).
    cbn [charge_of Nat.add] in *. subst count.
    destruct (Nat.ltb_spec0 (length paid) slots) as [Fits|Short].
    + rewrite Eq,(probe_pass E slots paid (j::tail) 0 ltac:(lia) Good).
      cbn [Nat.add probe_copy]. now rewrite (proj2 (Nat.ltb_lt _ _) Fits),Denied.
    + assert (Exists : nth_error ticks slots <> None).
      { apply nth_error_Some. rewrite Eq,length_app. cbn [length]. lia. }
      destruct (nth_error ticks slots) as [i|] eqn:At;[|contradiction].
      apply probe_at_capacity;[exact At|].
      rewrite Eq,firstn_app. replace (slots - length paid) with 0 by lia.
      cbn [firstn]. rewrite app_nil_r. exact (approvals_prefix E _ _ Good).
Qed.

Theorem capacity_prediction : forall E h n t,
  predict_copy E h n t =
  cap_answer (clone_slots E h t) (clone_schedule t (S n)) (source_prediction E n t).
Proof.
  intros. unfold predict_copy,source_prediction.
  pose proof (capacity_probe E (clone_schedule t (S n)) (clone_slots E h t)
    ltac:(rewrite schedule_length;apply slots_bound)) as Cap.
  rewrite schedule_length in Cap. exact Cap.
Qed.
