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
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Theorem number_append : forall raw h actions mid, number_log h raw = Some (actions,mid) ->
  forall more updates last, number_log mid more = Some (updates,last) ->
  number_log h (raw ++ more) = Some (actions ++ updates,last).
Proof.
  induction raw as [|e raw IH];intros h actions mid Hit more updates last Tail.
  - injection Hit as <- <-. exact Tail.
  - apply number_cons in Hit as (a & next & rest & -> & Step & End).
    cbn [app]. apply number_cons. exists a,next,(rest ++ updates).
    split;[reflexivity|]. split;[assumption|]. now apply (IH _ _ _ End).
Qed.

Theorem number_split : forall raw more h full last,
  number_log h (raw ++ more) = Some (full,last) ->
  exists actions updates mid, full = actions ++ updates /\
    number_log h raw = Some (actions,mid) /\ number_log mid more = Some (updates,last).
Proof.
  induction raw as [|e raw IH];intros more h full last Hit.
  - now exists [],full,h.
  - apply number_cons in Hit as (a & next & rest & -> & Step & End).
    destruct (IH _ _ _ _ End) as (before & after & mid & -> & L & R).
    exists (a::before),after,mid. split;[reflexivity|]. split;[|assumption].
    apply number_cons. now exists a,next,before.
Qed.

Theorem number_update : forall raw h actions mid, number_log h raw = Some (actions,mid) ->
  forall more full last,
  number_log h (raw ++ more) = Some (full,last) <->
  exists updates, full = actions ++ updates /\ number_log mid more = Some (updates,last).
Proof.
  intros * Run more full last. split.
  - intros Hit. destruct (number_split _ _ _ _ _ Hit) as (a & tail & t & Eq & First & Rest).
    rewrite Run in First. injection First as <- <-. now exists tail.
  - intros (tail & -> & End). exact (number_append _ _ _ _ Run _ _ _ End).
Qed.

Theorem failed_prefix : forall raw h, number_log h raw = None ->
  forall more, number_log h (raw ++ more) = None.
Proof.
  intros * No more. destruct (number_log h (raw ++ more)) as [[full last]|] eqn:Hit;[|reflexivity].
  destruct (number_split _ _ _ _ _ Hit) as (a & b & t & _ & Run & _). congruence.
Qed.

Theorem failed_tail : forall raw h actions mid, number_log h raw = Some (actions,mid) ->
  forall more, number_log h (raw ++ more) = None <-> number_log mid more = None.
Proof.
  intros * Run more. split.
  - intros No. destruct (number_log mid more) as [[p t]|] eqn:Hit;[|reflexivity].
    rewrite (number_append _ _ _ _ Run _ _ _ Hit) in No. discriminate.
  - intros No. destruct (number_log h (raw ++ more)) as [[p t]|] eqn:Hit;[|reflexivity].
    apply (number_update _ _ _ _ Run) in Hit as (q & _ & End). congruence.
Qed.

Theorem numbered_firstn : forall raw h actions last, number_log h raw = Some (actions,last) ->
  forall k, exists mid, number_log h (firstn k raw) = Some (firstn k actions,mid) /\
    number_log mid (skipn k raw) = Some (skipn k actions,last).
Proof.
  intros * Run k. destruct (le_dec k (length raw)) as [Le|Gt].
  - rewrite <- (firstn_skipn k raw) in Run.
    destruct (number_split _ _ _ _ _ Run) as (p & q & mid & -> & A & B).
    pose proof (address_log_length _ _ _ _ A) as Size.
    rewrite length_firstn,Nat.min_l in Size by assumption.
    assert (L : firstn k (p ++ q) = p).
    { rewrite <- Size,firstn_app,firstn_all,Nat.sub_diag,app_nil_r. reflexivity. }
    assert (R : skipn k (p ++ q) = q).
    { rewrite <- Size,skipn_app,skipn_all,Nat.sub_diag. reflexivity. }
    exists mid. now rewrite L,R.
  - pose proof (address_log_length _ _ _ _ Run).
    exists last. rewrite !firstn_all2,!skipn_all2 by lia. now split.
Qed.

Theorem number_failure : forall raw h, number_log h raw = None ->
  exists prefix e suffix actions mid, raw = prefix ++ e :: suffix /\
    number_log h prefix = Some (actions,mid) /\ address_step mid e = None.
Proof.
  induction raw as [|e raw IH];intros h No;[discriminate|].
  cbn [number_log] in No. destruct (address_step h e) as [[a t]|] eqn:Step.
  - destruct (number_log t raw) as [[p u]|] eqn:Run;[discriminate|].
    destruct (IH t Run) as (before & failed & after & actions & mid & Split & A & B).
    exists (e::before),failed,after,(a::actions),mid.
    split;[now rewrite Split|]. split;[|assumption]. apply number_cons. now exists a,t,actions.
  - now exists [],e,raw,[],h.
Qed.
