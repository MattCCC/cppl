From Stdlib Require Import ZArith String List Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert.
From CppL Require Import NativeKernelOrderedTableCopy NativeKernelLinearState
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule.
From CppL Require Import NativeCxxPlatform NativeKernelScalarCloneNode.
From CppL Require Import NativeKernelCloneCalls NativeKernelCloneClocks.
From CppL Require Import NativeKernelCloneSchedule.
From CppL Require Import NativeKernelClockOrder.
From CppL Require Import NativeKernelCloneLimit NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelNodeReservations NativeKernelNodeAttempts NativeKernelNodeRetry NativeKernelMeasuredClone NativeKernelMeasuredCopy NativeKernelSubtractCopy NativeKernelOrderedTableHistory NativeKernelPlacedSubtract NativeKernelScopedRecovery NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelEventCosts NativeKernelIssuedGrants NativeKernelAllocationRetirement NativeKernelCloneLog.
From CppL Require Import NativeKernelCloneSlots NativeKernelImageStorage NativeKernelAllocationCoverage.
From CppL Require Import NativeKernelSourceRefusal.
From CppL Require Import NativeKernelPlannedCopy.
Import ListNotations.
Local Open Scope exec_scope.


(* Predict the decision using the original service, without installing
   the limited platform or running the copy constructor. *)
Inductive copy_answer :=
| CopyFits
| CopyStops (count j : nat) (e : exception_kind).

Fixpoint probe_copy E slots used ticks : copy_answer :=
  match ticks with
  | [] => CopyFits
  | j :: tail =>
      if Nat.ltb used slots then
        match serves_node E j with
        | None => probe_copy E slots (S used) tail
        | Some e => CopyStops used j e
        end
      else CopyStops used j AllocationFailure
  end.

Definition predict_copy E h n t :=
  probe_copy E (clone_slots E h t) 0 (clone_schedule t (S n)).

Theorem probe_ready : forall E slots ticks used,
  used <= slots ->
  (probe_copy E slots used ticks = CopyFits <->
    used + length ticks <= slots /\ Forall (approves E) ticks).
Proof.
  induction ticks as [|j tail IH];intros used Bound.
  - cbn [length probe_copy]. split;[intros;split;[lia|constructor]|auto].
  - cbn [length probe_copy]. rewrite Forall_cons_iff. change (approves E j) with (serves_node E j = None).
    destruct (Nat.ltb_spec0 used slots) as [Less|Full].
    + destruct (serves_node E j) eqn:Answer.
      * split;[discriminate|intros [_ [Bad _]];discriminate].
      * rewrite IH by lia. split;[intros [H All];split;[lia|auto]|intros [H [_ All]];split;[lia|auto]].
    + split;[discriminate|lia].
Qed.

Theorem predict_ready : forall E h n t, predict_copy E h n t = CopyFits <-> can_clone E h n t.
Proof.
  intros. unfold predict_copy,can_clone. rewrite probe_ready by lia.
  cbn [Nat.add]. now rewrite schedule_length,slots_sufficient.
Qed.

Lemma probe_pass : forall E slots paid rest used,
  used + length paid <= slots -> Forall (approves E) paid ->
  probe_copy E slots used (paid ++ rest) = probe_copy E slots (used + length paid) rest.
Proof.
  induction paid as [|j tail IH];intros rest used Size Paid.
  - now rewrite Nat.add_0_r.
  - apply Forall_cons_iff in Paid as [Ok All]. unfold approves in Ok.
    cbn [length] in Size. cbn [probe_copy app length].
    rewrite (proj2 (Nat.ltb_lt used slots) ltac:(lia)),Ok,(IH rest (S used) ltac:(lia) All).
    now rewrite Nat.add_succ_r.
Qed.

Theorem predict_refused : forall E h t n limit e count,
  refusal_prefix E h t n limit e count ->
  exists j, predict_copy E h n t = CopyStops count j e /\
    nth_error (clone_schedule t (S n)) count = Some j /\ S n <= j < limit.
Proof.
  intros * Prefix. pose proof (proj1 (refusal_bound _ _ _ _ _ _ _ Prefix)) as Bound.
  destruct Prefix as (paid & j & tail & Eq & <- & [Start [Order All]] & Time & Why).
  assert (Approved : Forall (approves E) paid).
  { eapply Forall_impl;[|exact All]. cbv beta. intros k [_ Good]. exact Good. }
  exists j. split.
  - unfold predict_copy. rewrite Eq,(probe_pass _ _ _ _ 0 Bound Approved).
    cbn [Nat.add probe_copy]. destruct Why as [[Less Bad]|[Same ->]].
    + now rewrite (proj2 (Nat.ltb_lt _ _) Less),Bad.
    + rewrite Same. now rewrite Nat.ltb_irrefl.
  - split;[|lia]. rewrite Eq,nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

Theorem refusal_unique : forall E h t n limit other e e' count count',
  refusal_prefix E h t n limit e count ->
  refusal_prefix E h t n other e' count' ->
  count = count' /\ e = e'.
Proof.
  intros * A B.
  destruct (predict_refused _ _ _ _ _ _ _ A) as (j & First & _).
  destruct (predict_refused _ _ _ _ _ _ _ B) as (k & Second & _).
  rewrite First in Second. now injection Second.
Qed.

Theorem refused_prediction : forall E h n t limit e, refused_copy E h n t limit e ->
  exists count j, predict_copy E h n t = CopyStops count j e /\
    count < length (cells t) /\ S n + count <= j < limit.
Proof.
  intros * (count & ps & full & Prefix & _).
  destruct (predict_refused _ _ _ _ _ _ _ Prefix) as (j & Stop & Where & Time).
  exists count,j. split;[exact Stop|].
  pose proof (refusal_bound _ _ _ _ _ _ _ Prefix) as [_ [Size _]].
  destruct Prefix as (paid & k & tail & Eq & <- & All & _).
  rewrite Eq,nth_error_app2 in Where by lia. rewrite Nat.sub_diag in Where. injection Where as ->.
  pose proof (clone_window _ _ _ _ (clocks_calls _ _ _ _ All)). lia.
Qed.
