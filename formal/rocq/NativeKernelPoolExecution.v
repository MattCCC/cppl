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


Definition numbered n e :=
  match e with GrantBlock id _ => id = n | DropBlock _ _ => True end.

Definition advance_serial n e :=
  match e with GrantBlock _ _ => S n | DropBlock _ _ => n end.

Fixpoint numbered_from n events :=
  match events with
  | [] => True
  | e::tail => numbered n e /\ numbered_from (advance_serial n e) tail
  end.

Theorem step_numbered : forall h e t, arena_step h e = Some t ->
  numbered (serial h) e /\ serial t = advance_serial (serial h) e.
Proof.
  intros * Step. destruct e.
  - apply permit_block in Step as [-> [_ ->]]. now split.
  - apply drop_block in Step as (? & ? & _ & _ & ->). now split.
Qed.

Theorem replay_numbered : forall events h t,
  replay_events h events = Some t -> numbered_from (serial h) events.
Proof.
  induction events as [|e events IH]; intros h t Run;[exact I|].
  cbn [replay_events] in Run. destruct (arena_step h e) as [mid|] eqn:Step;try discriminate.
  destruct (step_numbered _ _ _ Step) as [Ok Eq].
  split;[assumption|]. rewrite <- Eq. exact (IH _ _ Run).
Qed.

Theorem assign_step : forall blocks reserve,
  disjoint (blocks ++ map snd reserve) ->
  forall pool n e a post, pool_partition blocks pool -> numbered n e ->
  assign_slot pool e = Some (a,post) ->
  arena_step (Arena n (occupied pool ++ reserve)) a =
    Some (Arena (advance_serial n e) (occupied post ++ reserve)).
Proof.
  intros * Safe pool n [id b|id addr] a post Part Num Assign.
  - destruct pool as [used [|c free]];[discriminate|].
    injection Assign as <- <-. cbn [numbered] in Num. subst id.
    apply permit_block. split;[reflexivity|]. split;[|reflexivity].
    unfold inventory. cbn [active occupied]. rewrite map_app.
    exact (vacant_room _ _ _ _ _ Safe Part).
  - cbn [assign_slot] in Assign.
    destruct (take_grant id (occupied pool)) as [[c rest]|] eqn:Take;[|discriminate].
    injection Assign as <- <-. exact (drop_from_slot n _ reserve _ _ _ Take).
Qed.

Theorem assign_execute : forall events blocks reserve,
  disjoint (blocks ++ map snd reserve) ->
  forall pool n actions last, pool_partition blocks pool -> numbered_from n events ->
  assign_all pool events = Some (actions,last) ->
  replay_events (Arena n (occupied pool ++ reserve)) actions =
    Some (Arena (n + grant_count events) (occupied last ++ reserve)).
Proof.
  induction events as [|e events IH]; intros blocks reserve Safe pool n actions last Part Num Run.
  - injection Run as <- <-. now rewrite Nat.add_0_r.
  - destruct Num as [Fresh Num]. apply assign_cons in Run as (a & mid & rest & -> & Step & End).
    cbn [replay_events]. rewrite (assign_step _ _ Safe _ _ _ _ _ Part Fresh Step).
    rewrite (IH _ _ Safe _ _ _ _ (assigned_partition _ _ Part _ _ _ Step) Num End).
    destruct e;cbn [advance_serial grant_count];now rewrite ?Nat.add_succ_r.
Qed.

Theorem assign_initial : forall events h blocks actions last, disjoint (blocks ++ inventory h) ->
  numbered_from (serial h) events ->
  assign_all (empty_pool blocks) events = Some (actions,last) ->
  replay_events h actions = Some (Arena (serial h + grant_count events) (occupied last ++ active h)).
Proof.
  intros * Safe Num Run. destruct h as [n held].
  exact (assign_execute _ _ held Safe _ _ _ _ (initially_idle blocks) Num Run).
Qed.
