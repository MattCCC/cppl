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
Import ListNotations.
Local Open Scope exec_scope.


Definition clone_slots E h t := length (attempted_nodes E (inventory h) (length (cells t))).
Definition copy_service E h n t :=
  stop_at E (clone_schedule t (S n)) (clone_slots E h t).
Definition planned_local E h n t a := copy_local (copy_service E h n t) a.

Lemma slots_bound : forall E h t, clone_slots E h t <= length (cells t).
Proof. intros. apply attempt_bound. Qed.

Theorem slots_iff : forall E h t k, k <= length (cells t) ->
  (k <= clone_slots E h t <-> exists ps, place_nodes E (inventory h) k = Some ps).
Proof.
  intros * Count. rewrite (prefix_search E (length (cells t))) by exact Count.
  unfold clone_slots. destruct (Nat.leb_spec0 k (length (attempted_nodes E (inventory h) (length (cells t))))).
  - split;[intros; eexists;reflexivity|auto].
  - split;[lia|intros [ps Eq];discriminate].
Qed.

Theorem slots_sufficient : forall E h t,
  length (cells t) <= clone_slots E h t <-> space_for E (inventory h) (length (cells t)).
Proof.
  intros. rewrite slots_iff by lia. split.
  - intros [ps Placed]. destruct (place_nodes_sound _ _ _ _ Placed) as [Size Shape].
    rewrite <- Size. exact (placed_capacity _ _ _ Shape).
  - apply place_nodes_complete.
Qed.

Theorem slots_full : forall E h t, arena_ok h -> clone_slots E h t < length (cells t) ->
  ~ exists ps full, length ps = S (clone_slots E h t) /\ Forall (appropriate E) ps /\
    replay_events h (grant_nodes E (serial h) ps) = Some full.
Proof.
  intros * Ok Less. exact (capacity_is_maximal _ _ _ Ok Less).
Qed.

Theorem clone_unchanged : forall E h t n, space_for E (inventory h) (length (cells t)) ->
  copy_service E h n t = E.
Proof.
  intros * Room. unfold copy_service,stop_at.
  pose proof (proj2 (slots_sufficient E h t) Room) as Enough.
  assert (Skip : nth_error (clone_schedule t (S n)) (clone_slots E h t) = None).
  { apply nth_error_None. now rewrite schedule_length. }
  now rewrite Skip.
Qed.

Theorem clone_permitted : forall E h n t,
  Forall (approves (copy_service E h n t)) (clone_schedule t (S n)) <->
  space_for E (inventory h) (length (cells t)) /\
  Forall (approves E) (clone_schedule t (S n)).
Proof.
  intros. unfold copy_service. now rewrite all_services,schedule_length,slots_sufficient.
Qed.

Theorem slot_layout : forall E h t, arena_ok h ->
  forall k, k <= clone_slots E h t ->
  let ps := firstn k (attempted_nodes E (inventory h) (length (cells t))) in
  length ps = k /\ physical E (inventory h) ps /\
  exists full, replay_events h (grant_nodes E (serial h) ps) = Some full /\
    serial full = serial h + k /\
    replay_events full (release_nodes E (serial h) ps) = Some (Arena (serial full) (active h)).
Proof.
  intros * Ok k Size ps.
  assert (Plan : place_nodes E (inventory h) k = Some ps).
  { pose proof (slots_bound E h t).
    rewrite (prefix_search E (length (cells t))) by lia.
    unfold clone_slots in Size. now rewrite (proj2 (Nat.leb_le _ _) Size). }
  destruct (place_nodes_sound _ _ _ _ Plan) as [Count Placed].
  split;[exact Count|]. split;[exact (proj1 (layout_placement _ _ _ (proj2 (proj2 Ok))) Placed)|].
  destruct (place_reservations E _ _ Ok Placed) as (full & In & _ & Clock & _ & Out).
  exists full. rewrite Count in Clock. exact (conj In (conj Clock Out)).
Qed.
