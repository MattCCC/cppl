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
Import ListNotations.
Local Open Scope exec_scope.


Definition can_clone E h n t :=
  space_for E (inventory h) (length (cells t)) /\
  Forall (approves E) (clone_schedule t (S n)).

Definition refused_copy E h n t limit e :=
  exists count ps full,
    refusal_prefix E h t n limit e count /\
    ps = firstn count (attempted_nodes E (inventory h) (length (cells t))) /\
    length ps = count /\ physical E (inventory h) ps /\
    replay_events h (grant_nodes E (serial h) ps) = Some full /\
    serial full = serial h + count /\
    scoped_run h (node_cycle E (serial h) ps) (Arena (serial full) (active h)) [] /\
    ((count < clone_slots E h t /\ space_for E (inventory h) (S count)) \/
     (count = clone_slots E h t /\ e = AllocationFailure /\
      ~ space_for E (inventory h) (S count) /\ forall p, room_for E (inventory full) p <> true)).

Theorem stopped_unwind : forall E h n t limit e,
  arena_ok h -> stopped_clone (copy_service E h n t) t (S n) limit e ->
  refused_copy E h n t limit e.
Proof.
  intros * Ok Stop.
  destruct (stopped_prefix _ _ _ _ _ _ Stop) as [count Fail].
  destruct (refusal_bound _ _ _ _ _ _ _ Fail) as (Bound & Short & Clock).
  pose (ps := firstn count (attempted_nodes E (inventory h) (length (cells t)))).
  destruct (slot_layout _ _ _ Ok _ Bound) as (Size & Fit & full & Grant & Time & Drop).
  assert (Run : replay_events h (node_cycle E (serial h) ps) = Some (Arena (serial full) (active h))).
  { unfold node_cycle,ps. rewrite replay_append,Grant. exact Drop. }
  exists count,ps,full. split;[exact Fail|]. split;[reflexivity|]. split;[exact Size|].
  split;[exact Fit|]. split;[exact Grant|]. split;[exact Time|].
  split;[exact (conj Ok (conj Run (owns_empty _ (replay_preserves _ _ _ Ok Run))))|].
  destruct (Nat.eq_dec count (clone_slots E h t)) as [Equal|NotFull].
  - right. destruct (exhausted_reason _ _ _ _ _ _ _ Fail Equal) as [Bad Absent].
    split;[exact Equal|]. split;[exact Bad|]. split;[exact Absent|].
    eapply (no_extra_slot E h t ps full Ok);unfold ps;[lia|lia|exact Fit|exact Grant|lia].
  - left. split;[lia|]. exact (early_room _ _ _ _ _ _ _ Fail ltac:(lia)).
Qed.

Theorem planned_copy_local : forall E h M n a t R,
  arena_ok h -> table_holds index_domain index_less M a t -> below n M ->
  rows t = enc_terms R -> rows_fit R ->
  wp (planned_local E h n t a)
    (fun s r => copy_constructed M t n s r /\ can_clone E h n t /\
      next s = finish_clone t (S n) /\ clone_calls E (S n) (next s) (length R))
    (fun s e => memory s = M /\ only_allocation e /\ ~ can_clone E h n t /\
      refused_copy E h n t (next s) e)
    (State M n).
Proof.
  intros * Ok Table Bound Rows Fit.
  eapply wp_mono;[exact (measured_copy_local (copy_service E h n t) M n a t R Table Bound Rows Fit)| |].
  - intros s r [Post [Calls [Time Grants]]].
    pose proof (proj1 (clone_permitted _ _ _ _) Grants) as Ready.
    rewrite (clone_unchanged _ _ _ _ (proj1 Ready)) in Calls.
    exact (conj Post (conj Ready (conj Time Calls))).
  - intros s e (Mem & Failure & Stop).
    split;[exact Mem|]. split;[exact (proj1 (denied_class _ _ _ _ _ Failure))|].
    split;[|exact (stopped_unwind _ _ _ _ _ _ Ok Stop)].
    intros Ready. exact (reject_excludes_success _ _ _ _ Stop (proj2 (clone_permitted _ _ _ _) Ready)).
Qed.
