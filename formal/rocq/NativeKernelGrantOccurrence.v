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
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Theorem origin_issued : forall raw actions last, read_addresses raw = Some (actions,last) ->
  forall i id b, grant_origin raw i = Some (id,b) ->
  nth_error actions i = Some (GrantBlock id b).
Proof.
  intros * Run i id b Hit. apply origin_parts in Hit as (p & q & -> & -> & ->).
  destruct (number_split _ _ _ _ _ Run) as (xs & ys & mid & -> & Left & Right).
  apply number_cons in Right as (a & t & tail & -> & Step & End).
  apply address_step_parts in Step as [Name _]. injection Name as <-.
  rewrite (address_count _ _ _ Left).
  pose proof (address_log_length _ _ _ _ Left) as Size.
  rewrite nth_error_app2 by lia. now rewrite Size,Nat.sub_diag.
Qed.

Theorem origin_from_grant : forall raw actions last, read_addresses raw = Some (actions,last) ->
  forall i id b, nth_error actions i = Some (GrantBlock id b) ->
  grant_origin raw i = Some (id,b).
Proof.
  intros * Run i id b Pos.
  pose proof (proj1 (number_checked _ _ _ _ Run)) as Erasure.
  destruct (nth_error_split _ _ Pos) as (xs & ys & -> & Size).
  unfold erase_tickets in Erasure. rewrite map_app in Erasure. subst raw.
  destruct (number_split _ _ _ _ _ Run) as (p & q & mid & Shape & Left & Right).
  pose proof (address_log_length _ _ _ _ Left) as Width. rewrite length_map in Width.
  assert (T : firstn (length xs) (p ++ q) = p).
  { rewrite <- Width,firstn_app,firstn_all,Nat.sub_diag,app_nil_r. reflexivity. }
  rewrite <- Shape,firstn_app,firstn_all,Nat.sub_diag,app_nil_r in T.
  subst p. apply app_inv_head in Shape. subst q.
  apply number_cons in Right as (a & next & rest & Eq & Step & _).
  injection Eq as <- <-. apply address_step_parts in Step as [Name _].
  cbn [map forget_number identify_event] in Name. injection Name as Clock.
  apply origin_parts. exists (map forget_number xs),(map forget_number ys).
  split;[reflexivity|]. split;[rewrite length_map;lia|].
  rewrite <- (address_count _ _ _ Left). now symmetry.
Qed.

Theorem origin_issued_iff : forall raw actions last, read_addresses raw = Some (actions,last) ->
  forall i id b, grant_origin raw i = Some (id,b) <->
  nth_error actions i = Some (GrantBlock id b).
Proof.
  intros * Run i id b. split;[exact (origin_issued _ _ _ Run _ _ _)|
    exact (origin_from_grant _ _ _ Run _ _ _)].
Qed.

Theorem grant_occurred : forall raw actions last, read_addresses raw = Some (actions,last) ->
  forall id b, In (GrantBlock id b) actions <-> exists i, grant_origin raw i = Some (id,b).
Proof.
  intros * Run id b. split.
  - intros Hit. apply In_nth_error in Hit as (i & At). exists i.
    exact (origin_from_grant _ _ _ Run _ _ _ At).
  - intros (i & From). exact (nth_error_In _ _ (origin_issued _ _ _ Run _ _ _ From)).
Qed.

Theorem origin_clock : forall raw actions last, read_addresses raw = Some (actions,last) ->
  forall i id b, grant_origin raw i = Some (id,b) ->
  exists h t, read_addresses (firstn i raw) = Some (firstn i actions,h) /\
    serial h = id /\ arena_step h (GrantBlock id b) = Some t.
Proof.
  intros * Run i id b Orig.
  destruct (numbered_firstn _ _ _ _ Run i) as (h & First & Rest).
  apply origin_parts in Orig as (p & q & -> & -> & ->).
  rewrite skipn_app,skipn_all,Nat.sub_diag in Rest.
  apply number_cons in Rest as (a & t & tail & Eq & Step & _).
  apply address_step_parts in Step as [Name Grant]. injection Name as <-.
  pose proof (address_count _ _ _ First) as Size.
  rewrite firstn_app,firstn_all,Nat.sub_diag,app_nil_r in Size.
  exists h,t. split;[assumption|]. split;[assumption|]. now rewrite <- Size.
Qed.
