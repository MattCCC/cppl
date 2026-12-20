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
From CppL Require Import NativeKernelNumberRecovery.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Theorem address_release_step : forall h id b, arena_ok h -> different_bases (active h) ->
  In (id,b) (active h) -> exists t,
    address_step h (ReleaseAt (base b)) = Some (DropBlock id (base b),t) /\ retired t id.
Proof.
  intros * OK Distinct Here.
  destruct (take_member _ _ _ (proj1 (proj2 OK)) Here) as (rest & Take).
  set (t := Arena (serial h) rest).
  assert (Step : arena_step h (DropBlock id (base b)) = Some t).
  { apply drop_block. exists b,rest. now split. }
  exists t. split;[|exact (dropping_retires _ _ _ _ OK Step)].
  apply address_step_iff. split;[reflexivity|]. split;[assumption|].
  exists b. exact (known_grant _ Distinct _ _ Here).
Qed.

Theorem release_reuse : forall h id b t, arena_ok h -> In (id,b) (active h) ->
  address_step h (ReleaseAt (base b)) = Some (DropBlock id (base b),t) ->
  address_step t (ReserveAt b) =
    Some (GrantBlock (serial t) b,Arena (S (serial t)) ((serial t,b)::active t)).
Proof.
  intros * OK Here Release. apply address_step_iff in Release as (_ & Step & One).
  destruct (block_reusable _ _ _ _ OK Step) as (c & Eq & Live & Reuse).
  destruct One as (x & Unique).
  destruct (only_grant_unique _ _ _ _ Unique _ _ Here eq_refl) as [_ B].
  destruct (only_grant_unique _ _ _ _ Unique _ _ Live Eq) as [_ C].
  assert (Same : c = b) by congruence. rewrite Same in Reuse. apply address_step_iff. exact (conj eq_refl (conj Reuse I)).
Qed.

Theorem address_rebound : forall h id b t u,
  arena_ok h -> positive_sizes h ->
  arena_step h (DropBlock id (base b)) = Some t ->
  arena_step t (GrantBlock (serial t) b) = Some u ->
  (0 < extent b)%Z ->
  id <> serial t /\ arena_step u (DropBlock id (base b)) = None /\
  address_step u (ReleaseAt (base b)) =
    Some (DropBlock (serial t) (base b),Arena (S (serial t)) (active t)).
Proof.
  intros * OK Pos Drop Grant Bytes.
  destruct (displaced_address _ _ _ _ _ _ OK Drop Grant) as (Ne & _ & Gone & New).
  split;[assumption|]. split;[assumption|].
  pose proof (step_preserves _ _ _ (step_preserves _ _ _ OK Drop) Grant) as Next.
  pose proof (positive_step h (DropBlock id (base b)) t Pos I Drop) as Mid.
  exact (recoverable_step _ _ _ Next (positive_step t (GrantBlock (serial t) b) u Mid Bytes Grant) New).
Qed.

Theorem raw_ambiguity_after_reuse : forall h id b t u, arena_ok h ->
  arena_step h (DropBlock id (base b)) = Some t ->
  arena_step t (GrantBlock (serial t) b) = Some u ->
  exists stale current last, stale <> current /\ forget_number stale = forget_number current /\
    arena_step u stale = None /\ arena_step u current = Some last.
Proof.
  intros * OK Drop Grant.
  destruct (displaced_address _ _ _ _ _ _ OK Drop Grant) as (Ne & _ & Gone & New).
  exists (DropBlock id (base b)),(DropBlock (serial t) (base b)),(Arena (S (serial t)) (active t)).
  split;[congruence|]. split;[reflexivity|now split].
Qed.

Theorem release_must_match : forall h a t id b, address_step h (ReleaseAt (base b)) = Some (a,t) ->
  In (id,b) (active h) -> a = DropBlock id (base b).
Proof.
  intros * Run Here.
  destruct (release_current _ _ _ _ Run) as (key & c & Eq & _ & _ & Unique).
  destruct (Unique _ _ Here eq_refl) as [-> _]. assumption.
Qed.

Theorem no_second_release : forall h addr a t, arena_ok h ->
  address_step h (ReleaseAt addr) = Some (a,t) ->
  address_step t (ReleaseAt addr) = None.
Proof.
  intros * OK Release.
  destruct (release_current _ _ _ _ Release) as (id & b & -> & _ & _ & Unique).
  apply address_step_iff in Release as (_ & Step & _).
  destruct (dropping_retires _ _ _ _ OK Step) as [_ Gone].
  apply address_absent. intros key c Here Eq.
  apply drop_block in Step as (v & rest & Take & _ & ->).
  assert (Original : In (key,c) (active h)).
  { eapply Permutation_in;[exact (Permutation_sym (take_perm _ _ _ _ Take))|]. now right. }
  destruct (Unique _ _ Original Eq) as [-> _].
  exact (Gone (in_map (@fst nat block) _ (id,c) Here)).
Qed.
