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
Import ListNotations.
Local Open Scope exec_scope.


Definition refusal_prefix E h t n limit e count :=
  exists paid j tail,
    clone_schedule t (S n) = paid ++ j :: tail /\ length paid = count /\
    paid_clocks E (S n) j paid /\ j < limit /\
    ((count < clone_slots E h t /\ serves_node E j = Some e) \/
     (count = clone_slots E h t /\ e = AllocationFailure)).

Theorem stopped_prefix : forall E h t n limit e,
  stopped_clone (copy_service E h n t) t (S n) limit e ->
  exists count, refusal_prefix E h t n limit e count.
Proof.
  intros * Stop.
  destruct (stopped_clocks _ _ _ _ _ Stop) as (paid & j & tail & Eq & Times & Bad & Time).
  destruct Times as [Start [Order All]].
  assert (Use : Forall (approves (copy_service E h n t)) paid).
  { eapply Forall_impl;[|exact All]. cbv beta. intros k [_ Granted]. exact Granted. }
  destruct (limited_refusal _ _ _ _ _ _ _ _ Eq Use Bad) as [Size [Permit Reason]].
  exists (length paid),paid,j,tail. split;[exact Eq|]. split;[reflexivity|]. split.
  - split;[exact Start|]. split;[exact Order|].
    rewrite Forall_forall in All,Permit |- *. intros k InPaid.
    exact (conj (proj1 (All k InPaid)) (Permit k InPaid)).
  - exact (conj Time Reason).
Qed.

Theorem refusal_bound : forall E h t n limit e count,
  refusal_prefix E h t n limit e count ->
  count <= clone_slots E h t /\ count < length (cells t) /\ S n + count < limit.
Proof.
  intros * (paid & j & tail & Eq & <- & Clocks & Time & Why).
  pose proof (schedule_length t (S n)) as Size. rewrite Eq,length_app in Size. cbn [length] in Size.
  pose proof (clone_window _ _ _ _ (clocks_calls _ _ _ _ Clocks)). lia.
Qed.

Lemma grant_nodes_append : forall E xs ys start,
  grant_nodes E start (xs ++ ys) =
    grant_nodes E start xs ++ grant_nodes E (start + length xs) ys.
Proof.
  intros E xs. induction xs as [|p tail IH];intros ys start;cbn [grant_nodes app length].
  - now rewrite Nat.add_0_r.
  - rewrite IH,Nat.add_succ_r. reflexivity.
Qed.

Theorem no_extra_slot : forall E h t ps full, arena_ok h ->
  length ps = clone_slots E h t -> clone_slots E h t < length (cells t) ->
  physical E (inventory h) ps ->
  replay_events h (grant_nodes E (serial h) ps) = Some full ->
  serial full = serial h + length ps ->
  forall p, room_for E (inventory full) p <> true.
Proof.
  intros * Ok Size Short [_ All] Run Clock p Fit.
  pose proof (replay_preserves _ _ _ Ok Run) as Full.
  pose proof (proj2 (proj1 (room_physical _ _ _ (proj2 (proj2 Full))) Fit)) as Good.
  apply (slots_full _ _ _ Ok Short). exists (ps ++ [p]),(push_node E full p).
  split;[rewrite length_app;cbn [length];lia|].
  split;[apply Forall_app;split;[exact All|constructor;[exact Good|constructor]]|].
  rewrite grant_nodes_append,replay_append,Run,<- Clock.
  cbn [grant_nodes replay_events]. now rewrite (node_can_enter _ _ _ Full Fit).
Qed.

Theorem early_room : forall E h t n limit e count,
  refusal_prefix E h t n limit e count ->
  count < clone_slots E h t -> space_for E (inventory h) (S count).
Proof.
  intros * Stop Early. pose proof (slots_bound E h t).
  destruct (proj1 (slots_iff E h t (S count) ltac:(lia)) Early) as [ps Plan].
  destruct (place_nodes_sound _ _ _ _ Plan) as [Size Packed].
  rewrite <- Size. exact (placed_capacity _ _ _ Packed).
Qed.

Theorem exhausted_reason : forall E h t n limit e count,
  refusal_prefix E h t n limit e count -> count = clone_slots E h t ->
  e = AllocationFailure /\ ~space_for E (inventory h) (S count).
Proof.
  intros * Stop Full. destruct (refusal_bound _ _ _ _ _ _ _ Stop) as [_ [Size _]].
  destruct Stop as (paid & j & tail & _ & _ & _ & _ & [[Earlier _]|[_ ->]]);[lia|].
  split;[reflexivity|]. apply (proj1 (no_room_exact E (inventory h) (S count))).
  rewrite Full. apply failed_next. unfold clone_slots in Full. lia.
Qed.
