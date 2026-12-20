From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
From CppL Require Import NativeKernelTicketShape NativeKernelIdleSlots.
From CppL Require Import NativeKernelSlotAssignment NativeKernelTicketRemoval.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Lemma nonempty_idle : forall blocks pool, pool_partition blocks pool ->
  length (occupied pool) < length blocks -> exists b tail, idle pool = b::tail.
Proof.
  intros * Part Spare. pose proof (pool_total _ _ Part) as Total.
  destruct (idle pool) as [|b tail];[simpl in Total;lia|now exists b,tail].
Qed.

Theorem can_assign : forall blocks pool n xs reserve e after,
  pool_partition blocks pool -> map fst xs = pool_keys pool ->
  keeps (map fst reserve) e ->
  arena_step (Arena n (xs ++ reserve)) e = Some after ->
  adjust_load (length (occupied pool)) e <= length blocks ->
  exists a mid tail, assign_slot pool e = Some (a,mid) /\
    after = Arena (serial after) (tail ++ reserve) /\ map fst tail = pool_keys mid.
Proof.
  intros * Part Keys Keep Step Small. destruct e as [id b|id addr].
  - destruct (nonempty_idle _ _ Part Small) as (c & rest & Free).
    apply permit_block in Step as [_ [_ ->]].
    exists (GrantBlock id c),(Slots ((id,c)::occupied pool) rest),((id,b)::xs).
    split;[cbn [assign_slot];now rewrite Free|].
    split;[reflexivity|]. change (id :: map fst xs = id :: pool_keys pool). now rewrite Keys.
  - destruct (corresponding_drop _ _ _ _ _ _ _ Keep Step Keys) as (tail & c & rest & Eq & Take & Same).
    exists (DropBlock id (base c)),(Slots rest (c::idle pool)),tail.
    split;[cbn [assign_slot];now rewrite Take|]. rewrite Eq. now split.
Qed.

Lemma replay_cons_step : forall h e events final,
  replay_events h (e::events) = Some final ->
  exists mid, arena_step h e = Some mid /\ replay_events mid events = Some final.
Proof.
  intros * Run. cbn [replay_events] in Run.
  destruct (arena_step h e) as [mid|];[now exists mid|discriminate].
Qed.

Theorem assignment_possible : forall events blocks pool n xs reserve last,
  pool_partition blocks pool -> map fst xs = pool_keys pool ->
  Forall (keeps (map fst reserve)) events ->
  replay_events (Arena n (xs ++ reserve)) events = Some last ->
  high_water (length (occupied pool)) events <= length blocks ->
  exists actions final tail, assign_all pool events = Some (actions,final) /\
    last = Arena (serial last) (tail ++ reserve) /\ map fst tail = pool_keys final.
Proof.
  induction events as [|e events IH]; intros blocks pool n xs reserve last Part Keys Safe Run Bound.
  - injection Run as <-. now exists [],pool,xs.
  - apply Forall_cons_iff in Safe as [Keep Safe].
    destruct (replay_cons_step _ _ _ _ Run) as (after & Step & End).
    cbn [high_water] in Bound.
    pose proof (water_initial events (adjust_load (length (occupied pool)) e)) as Start.
    destruct (can_assign _ _ _ _ _ _ _ Part Keys Keep Step ltac:(lia))
      as (a & mid & tail & Assigned & Eq & Match).
    rewrite Eq in End.
    pose proof (assigned_partition _ _ Part _ _ _ Assigned) as New.
    assert (Small : high_water (length (occupied mid)) events <= length blocks).
    { rewrite (proj2 (assigned_shape _ _ _ _ Assigned)). lia. }
    destruct (IH _ _ _ _ _ _ New Match Safe End Small)
      as (rest & final & live & Next & Done & Last).
    exists (a::rest),final,live. split;[|now split].
    apply assign_cons. now exists a,mid,rest.
Qed.

Theorem assignment_exact : forall events blocks pool n xs reserve last,
  pool_partition blocks pool -> map fst xs = pool_keys pool ->
  Forall (keeps (map fst reserve)) events ->
  replay_events (Arena n (xs ++ reserve)) events = Some last ->
  ((exists actions final, assign_all pool events = Some (actions,final)) <->
   high_water (length (occupied pool)) events <= length blocks).
Proof.
  intros * Part Keys Safe Run. split.
  - intros (actions & final & Hit). exact (proj2 (assign_bound _ _ _ Part _ _ Hit)).
  - intros Small. destruct (assignment_possible _ _ _ _ _ _ _ Part Keys Safe Run Small)
      as (actions & final & tail & Hit & _). now exists actions,final.
Qed.
