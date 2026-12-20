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

(* Reconstruct the addresses and ticket numbers from predictions. The
   interpreter results supply the clocks, without resetting them on a throw. *)
Fixpoint retry_log E h t n (tries : list (nat * state * exception_kind))
    : option (list allocation_action * arena) :=
  match tries with
  | [] => Some ([],h)
  | (_,s,_) :: rest =>
      match predict_copy E h n t with
      | CopyFits => None
      | CopyStops k _ _ =>
          match retry_log E (after_refusal h k) t (next s) rest with
          | None => None
          | Some (tail,final) => Some (refusal_events E h t k ++ tail, final)
          end
      end
  end.

Theorem refusal_peak : forall E h n t limit e k j,
  refused_copy E h n t limit e -> predict_copy E h n t = CopyStops k j e ->
  forall slots, k <= slots -> peak_limit h (refusal_events E h t k) slots.
Proof.
  intros * Reject Pred slots Enough prefix suffix Cut.
  pose proof (predicted_release _ _ _ _ _ _ _ _ Reject Pred) as Scope.
  destruct (scoped_prefix _ _ _ _ Scope _ _ Cut) as (mid & local & [_ [Steps Own]] & Clocks & Bound).
  exists mid,local. split;[exact Steps|]. split;[exact Own|].
  cbn [after_refusal serial] in *. lia.
Qed.

Theorem retry_replay : forall E h M a t R n tries last,
  copy_failures E h M a t n tries last -> retry_source M a t R n ->
  forall g, active g = active h -> arena_ok g ->
  exists trace final,
    retry_log E g t n tries = Some (trace,final) /\
    scoped_run g trace final [] /\
    peak_limit g trace (length R - 1) /\
    serial final + length tries <= serial g + length tries * length R /\
    serial final + n + 2 * length tries <= serial g + last.
Proof.
  intros * Run. induction Run as [n|n d s e rest last One More IH];
    intros Source g Same Ok.
  - exists [],g. split;[reflexivity|]. split;[exact (conj Ok (conj eq_refl (owns_empty _ Ok)))|].
    split.
    + intros [|step prefix] suffix Cut;[|discriminate].
      exists g,[]. split;[reflexivity|]. split;[exact (owns_empty _ Ok)|cbn;lia].
    + cbn [length Nat.mul]. lia.
  - assert (Current : failed_copy E g M a t n d s e).
    { unfold failed_copy. rewrite (proj1 (restored_plan E h g n t a Same)). exact One. }
    destruct (retry_step E g M a t R n d s e Ok Source Current)
      as (_ & _ & Next & Reject & k & j & Pred & Small & Clock).
    pose proof (predicted_release _ _ _ _ _ _ _ _ Reject Pred) as Scope.
    destruct (IH Next (after_refusal g k) Same (proj1 (proj2 (proj2 Scope))))
      as (tail & final & Replay & Later & Peak & Size & Time).
    exists (refusal_events E g t k ++ tail),final. split.
    + cbn [retry_log]. rewrite Pred,Replay. reflexivity.
    + split;[exact (closed_append _ _ _ _ _ Scope Later)|]. split.
      * exact (peak_append _ _ _ _ _ Scope
          (refusal_peak _ _ _ _ _ _ _ _ Reject Pred (length R - 1) ltac:(lia)) Peak).
      * cbn [serial after_refusal] in Size,Time. cbn [length]. rewrite Nat.mul_succ_l. lia.
Qed.

Theorem retry_audit : forall E h M a t R n tries last trace final,
  copy_failures E h M a t n tries last -> retry_source M a t R n -> arena_ok h ->
  retry_log E h t n tries = Some (trace,final) ->
  scoped_run h trace final [] /\ peak_limit h trace (length R - 1) /\
  active final = active h /\
  length trace = 2 * (serial final - serial h) /\
  length trace + 2 * length tries <= 2 * (length tries * length R) /\
  length trace + 4 * length tries <= 2 * (last - n) /\
  Forall (retired final) (issued trace).
Proof.
  intros * Run Source Ok Log.
  destruct (retry_replay E h M a t R n tries last Run Source h eq_refl Ok)
    as (events & g & Replay & Scope & Peak & Size & Time).
  rewrite Log in Replay. injection Replay as A B. subst events g.
  destruct (scoped_retirement _ _ _ Scope) as (Cost & Gone & _).
  split;[exact Scope|]. split;[exact Peak|].
  split;[exact (no_local_blocks _ _ (proj2 (proj2 Scope)))|].
  pose proof (serial_exact _ _ _ (proj1 (proj2 Scope))) as Serial.
  split;[exact Cost|]. split;[lia|]. split;[lia|exact Gone].
Qed.
