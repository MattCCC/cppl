From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
From CppL Require Import NativeKernelTicketShape NativeKernelIdleSlots.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Fixpoint assign_all pool events :=
  match events with
  | [] => Some ([],pool)
  | e::tail =>
      match assign_slot pool e with
      | None => None
      | Some (a,mid) =>
          match assign_all mid tail with
          | None => None
          | Some (rest,last) => Some (a::rest,last)
          end
      end
  end.

Theorem assign_cons : forall pool e events actions last,
  assign_all pool (e::events) = Some (actions,last) <->
  exists a mid rest, actions = a::rest /\ assign_slot pool e = Some (a,mid) /\
    assign_all mid events = Some (rest,last).
Proof.
  intros. cbn [assign_all]. split.
  - destruct (assign_slot pool e) as [[a mid]|] eqn:Step;[|discriminate].
    destruct (assign_all mid events) as [[rest final]|] eqn:End;[|discriminate].
    intros Eq. injection Eq as <- <-. exists a,mid,rest. auto.
  - intros (a & mid & rest & -> & Step & End). now rewrite Step,End.
Qed.

Theorem assign_join : forall events pool p mid, assign_all pool events = Some (p,mid) ->
  forall more q last, assign_all mid more = Some (q,last) ->
  assign_all pool (events ++ more) = Some (p ++ q,last).
Proof.
  induction events as [|e events IH]; intros pool p mid Run more q last Rest.
  - injection Run as <- <-. exact Rest.
  - apply assign_cons in Run as (a & next & tail & -> & Step & Run).
    cbn [app]. apply assign_cons. exists a,next,(tail ++ q).
    split;[reflexivity|]. split;[assumption|]. now apply (IH _ _ _ Run).
Qed.

Theorem assign_cut : forall events more pool actions last,
  assign_all pool (events ++ more) = Some (actions,last) ->
  exists p q mid, actions = p ++ q /\ assign_all pool events = Some (p,mid) /\
    assign_all mid more = Some (q,last).
Proof.
  induction events as [|e events IH]; intros more pool actions last Run.
  - now exists [],actions,pool.
  - apply assign_cons in Run as (a & next & tail & -> & Step & Run).
    destruct (IH _ _ _ _ Run) as (p & q & mid & -> & L & R).
    exists (a::p),q,mid. split;[reflexivity|]. split;[|assumption].
    apply assign_cons. now exists a,next,p.
Qed.

Theorem assigned_shape : forall pool e a mid, assign_slot pool e = Some (a,mid) ->
  ticket_action e = ticket_action a /\
  length (occupied mid) = adjust_load (length (occupied pool)) e.
Proof.
  intros pool [id b|id addr] a mid Step; cbn [assign_slot] in Step.
  - destruct (idle pool);[discriminate|]. injection Step as <- <-. now split.
  - destruct (take_grant id (occupied pool)) as [[b rest]|] eqn:Take;[|discriminate].
    injection Step as <- <-. split;[reflexivity|].
    rewrite (Permutation_length (take_perm _ _ _ _ Take)). reflexivity.
Qed.

Theorem assign_trace : forall events pool actions last, assign_all pool events = Some (actions,last) ->
  same_tickets events actions /\
  length (occupied last) = final_load (length (occupied pool)) events.
Proof.
  induction events as [|e events IH]; intros pool actions last Run.
  - injection Run as <- <-. now split.
  - apply assign_cons in Run as (a & mid & rest & -> & Step & End).
    destruct (assigned_shape _ _ _ _ Step) as [Same Size].
    destruct (IH _ _ _ End) as [Tail Final].
    split;[now apply same_tickets_cons|]. now rewrite Final,Size.
Qed.

Theorem assign_bound : forall events blocks pool, pool_partition blocks pool ->
  forall actions last, assign_all pool events = Some (actions,last) ->
  pool_partition blocks last /\ high_water (length (occupied pool)) events <= length blocks.
Proof.
  induction events as [|e events IH]; intros blocks pool Part actions last Run;
    pose proof (pool_total _ _ Part) as Total.
  - injection Run as <- <-. split;[assumption|simpl;lia].
  - apply assign_cons in Run as (a & mid & rest & -> & Step & End).
    destruct (IH _ _ (assigned_partition _ _ Part _ _ _ Step) _ _ End) as [Final Bound].
    rewrite (proj2 (assigned_shape _ _ _ _ Step)) in Bound. split;[assumption|simpl;lia].
Qed.
