From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


(* Erase addresses, retaining whether the ticket opened or closed. *)
Definition ticket_action e :=
  match e with GrantBlock id _ => (true,id) | DropBlock id _ => (false,id) end.
Definition same_tickets xs ys := map ticket_action xs = map ticket_action ys.

Lemma same_action_load : forall a b, ticket_action a = ticket_action b ->
  forall n, adjust_load n a = adjust_load n b.
Proof. intros a b H n. destruct a,b;try discriminate;reflexivity. Qed.

Theorem same_tickets_cons : forall a b xs ys, ticket_action a = ticket_action b ->
  same_tickets xs ys -> same_tickets (a::xs) (b::ys).
Proof. unfold same_tickets. intros. simpl. now f_equal. Qed.

Theorem same_tickets_split : forall xs ys zs, same_tickets (xs ++ ys) zs ->
  exists p q, zs = p ++ q /\ same_tickets xs p /\ same_tickets ys q.
Proof.
  unfold same_tickets. induction xs as [|a xs IH]; intros ys zs Eq.
  - now exists [],zs.
  - destruct zs as [|b zs];[discriminate|]. injection Eq as AB Rest.
    destruct (IH _ _ Rest) as (p & q & Split & L & R).
    exists (b::p),q. split;[now rewrite Split|]. simpl. now rewrite AB,L.
Qed.

Theorem same_tickets_append : forall xs ys p q, same_tickets xs p -> same_tickets ys q ->
  same_tickets (xs ++ ys) (p ++ q).
Proof. unfold same_tickets. intros * A B. now rewrite !map_app,A,B. Qed.

Theorem same_tickets_size : forall xs ys, same_tickets xs ys -> length xs = length ys.
Proof.
  unfold same_tickets. intros * Eq. now rewrite <- (length_map ticket_action xs),Eq,length_map.
Qed.

Theorem same_tickets_pressure : forall xs ys, same_tickets xs ys ->
  forall n, final_load n xs = final_load n ys /\ high_water n xs = high_water n ys.
Proof.
  unfold same_tickets. induction xs as [|a xs IH];intros [|b ys] Eq n;try discriminate.
  - now split.
  - injection Eq as AB Rest. simpl. rewrite (same_action_load _ _ AB).
    destruct (IH _ Rest (adjust_load n b)) as [L P]. now rewrite L,P.
Qed.

Theorem same_tickets_count : forall xs ys, same_tickets xs ys ->
  grant_count xs = grant_count ys.
Proof.
  unfold same_tickets. induction xs as [|a xs IH];intros [|b ys] Eq;try discriminate.
  - reflexivity.
  - injection Eq as AB Rest. destruct a,b;try discriminate;simpl; now rewrite (IH _ Rest).
Qed.

Theorem same_tickets_clock : forall h xs mid ys last,
  same_tickets xs ys -> replay_events h xs = Some mid -> replay_events h ys = Some last ->
  serial mid = serial last.
Proof.
  intros * Shape A B. now rewrite (serial_exact _ _ _ A),(serial_exact _ _ _ B),
    (same_tickets_count _ _ Shape).
Qed.

Theorem same_tickets_keep : forall xs ys, same_tickets xs ys -> forall ids,
  Forall (keeps ids) xs -> Forall (keeps ids) ys.
Proof.
  unfold same_tickets. induction xs as [|a xs IH];intros [|b ys] Eq ids K;try discriminate.
  - constructor.
  - injection Eq as AB Rest. inversion K;subst. constructor.
    + destruct a,b;try discriminate;cbn [keeps] in *;injection AB as Eq;subst;assumption.
    + now apply (IH _ Rest).
Qed.
