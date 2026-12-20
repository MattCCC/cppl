From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
From CppL Require Import NativeKernelAllocationRetirement NativeKernelAllocationReconcile NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationSnapshot.
From CppL Require Import NativeKernelUniqueBase.
From CppL Require Import NativeKernelAddressEvent.
From CppL Require Import NativeKernelAddressLog NativeKernelDistinctBase.
From CppL Require Import NativeKernelNumberRecovery NativeKernelNumberStream.
From CppL Require Import NativeKernelGrantOrdinal.
From CppL Require Import NativeKernelGrantPosition NativeKernelGrantOccurrence NativeKernelAddressReuse.
From CppL Require Import NativeKernelOriginList.
From CppL Require Import NativeKernelOwnerOrigins NativeKernelLiveOrigin.
From CppL Require Import NativeKernelImageContinuation NativeKernelImagePositions NativeKernelReleaseOrigin NativeKernelTaggedTrace NativeKernelTagCompleteness NativeKernelLifetimeAudit NativeKernelAuditPositions.
From CppL Require Import NativeKernelLifetimeSource NativeKernelOriginProtection NativeKernelTicketShape.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Definition reservation e := match e with ReserveAt _ => true | ReleaseAt _ => false end.
Definition same_requests p q := map reservation p = map reservation q.
Definition source_index e := match e with Obtain _ => None | ReturnFrom i _ => Some i end.
Definition same_origins p q := map source_index p = map source_index q.

Theorem requests_count : forall p q, same_requests p q -> reserve_count p = reserve_count q.
Proof.
  unfold same_requests. induction p as [|[b|a] p IH];intros [|[c|d] q] Eq;
    try discriminate;try reflexivity;injection Eq as Rest;simpl; now rewrite (IH _ Rest).
Qed.

Theorem requests_positions : forall p q, same_requests p q ->
  forall id, reserve_position p id = reserve_position q id.
Proof.
  unfold same_requests. induction p as [|[b|a] p IH];intros [|[c|d] q] Eq id;
    try discriminate;try reflexivity;injection Eq as Rest;destruct id;cbn [reserve_position];
    now rewrite ?(IH _ Rest).
Qed.

Theorem requests_owner_numbers : forall p q, same_requests p q ->
  forall positions, owner_numbers p positions = owner_numbers q positions.
Proof.
  intros * Shape positions.
  assert (Key : forall i, origin_number p i = origin_number q i).
  { intros i. destruct (origin_number p i) as [id|] eqn:Left.
    - symmetry. apply origin_number_iff. rewrite <- (requests_positions _ _ Shape).
      now apply origin_number_iff.
    - destruct (origin_number q i) as [id|] eqn:Right;[|reflexivity].
      apply origin_number_iff in Right. rewrite <- (requests_positions _ _ Shape) in Right.
      apply origin_number_iff in Right. congruence. }
  unfold owner_numbers. induction positions as [|i rest IH];[reflexivity|].
  cbn [translate_indices]. now rewrite Key,IH.
Qed.

Theorem ticket_requests : forall xs ys, same_tickets xs ys ->
  same_requests (erase_tickets xs) (erase_tickets ys).
Proof.
  unfold same_tickets,same_requests,erase_tickets.
  induction xs as [|a xs IH];intros [|b ys] Eq;try discriminate;[reflexivity|].
  injection Eq as AB Rest. destruct a,b;try discriminate;simpl;now rewrite (IH _ Rest).
Qed.

Theorem requests_snoc : forall p q, same_requests p q ->
  forall a b, ticket_action a = ticket_action b ->
    same_requests (p ++ [forget_number a]) (q ++ [forget_number b]).
Proof.
  unfold same_requests. intros * Eq a b AB. rewrite !map_app,Eq.
  destruct a,b;try discriminate;reflexivity.
Qed.

Theorem annotated_index : forall p q, same_requests p q ->
  forall a b, ticket_action a = ticket_action b ->
  forall e f, annotate_at p a = Some e -> annotate_at q b = Some f ->
  source_index e = source_index f.
Proof.
  intros * Eq [id c|id x] [key d|key y] Same e f E F;try discriminate;
    injection Same as <-;cbn [annotate_at] in E,F.
  - rewrite (requests_count _ _ Eq) in E. destruct (Nat.eqb id (reserve_count q));try discriminate.
    injection E as <-. injection F as <-. reflexivity.
  - rewrite (requests_positions _ _ Eq) in E.
    destruct (reserve_position q id);try discriminate. injection E as <-. injection F as <-. reflexivity.
Qed.

Theorem ticket_origins : forall xs ys, same_tickets xs ys ->
  forall p q, same_requests p q ->
  forall left right, attach_origins p xs = Some left -> attach_origins q ys = Some right ->
  same_origins left right.
Proof.
  unfold same_tickets. induction xs as [|a xs IH];intros [|b ys] Eq p q Old left right A B;
    try discriminate.
  - injection A as <-. injection B as <-. reflexivity.
  - injection Eq as AB Rest.
    apply attach_cons in A as (e & tail & -> & Step & End).
    apply attach_cons in B as (f & more & -> & Next & Done).
    unfold same_origins. cbn [map]. f_equal.
    + exact (annotated_index _ _ Old _ _ AB _ _ Step Next).
    + exact (IH _ Rest _ _ (requests_snoc _ _ Old _ _ AB) _ _ End Done).
Qed.
