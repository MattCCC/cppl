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
From CppL Require Import NativeKernelGrantPosition NativeKernelGrantOccurrence NativeKernelAddressReuse NativeKernelNodeNecessity NativeKernelGrantUnwind.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Theorem live_origin : forall raw actions last, read_addresses raw = Some (actions,last) ->
  forall id b, In (id,b) (active last) -> exists i,
    reserve_position raw id = Some i /\ grant_origin raw i = Some (id,b).
Proof.
  intros * Run id b Live.
  destruct (acquired_block _ _ _ _ _ (proj1 (address_audit _ _ _ Run)) Live) as [None|Present].
  - contradiction.
  - apply (grant_occurred _ _ _ Run) in Present as (i & Hit).
    exists i. split;[apply position_origin;now exists b|assumption].
Qed.

Theorem live_origin_block : forall raw actions last, read_addresses raw = Some (actions,last) ->
  forall i id b, grant_origin raw i = Some (id,b) ->
  forall c, In (id,c) (active last) -> b = c.
Proof.
  intros * Run i id b Hit c Inside.
  destruct (live_origin _ _ _ Run _ _ Inside) as (j & _ & Found).
  exact (proj2 (origin_unique _ _ _ _ _ _ Hit Found)).
Qed.

Theorem live_origin_key : forall raw actions last, read_addresses raw = Some (actions,last) ->
  forall i id b, grant_origin raw i = Some (id,b) ->
  (In id (map fst (active last)) <-> In (id,b) (active last)).
Proof.
  intros * Run i id b Hit. split.
  - intros Inside. apply in_map_iff in Inside as ([key v] & Eq & Live).
    cbn [fst] in Eq. subst key. now rewrite (live_origin_block _ _ _ Run _ _ _ Hit _ Live).
  - intros Live. exact (in_map (@fst nat block) _ (id,b) Live).
Qed.

Theorem origin_survival : forall raw actions last, read_addresses raw = Some (actions,last) ->
  forall i id b, grant_origin raw i = Some (id,b) ->
  (survives id b actions <-> ~ retired last id).
Proof.
  intros * Run i id b Hit. rewrite <- (surviving_grants _ _ (proj1 (address_audit _ _ _ Run)) id b).
  rewrite <- (live_origin_key _ _ _ Run _ _ _ Hit).
  assert (Past : id < serial last).
  { rewrite (address_count _ _ _ Run). exact (proj2 (origin_range _ _ _ _ Hit)). }
  unfold retired. split;[tauto|].
  destruct (in_dec Nat.eq_dec id (map fst (active last)));tauto.
Qed.

Theorem origin_retired : forall raw actions last, read_addresses raw = Some (actions,last) ->
  forall i id b, grant_origin raw i = Some (id,b) ->
    ~ In (id,b) (active last) -> retired last id.
Proof.
  intros * Run i id b Hit Gone. split.
  - rewrite (address_count _ _ _ Run). exact (proj2 (origin_range _ _ _ _ Hit)).
  - now rewrite (live_origin_key _ _ _ Run _ _ _ Hit).
Qed.

Theorem expired_origin : forall raw actions last, read_addresses raw = Some (actions,last) ->
  forall i id b, grant_origin raw i = Some (id,b) ->
    ~ In (id,b) (active last) ->
  forall more updates t, read_addresses (raw ++ more) = Some (updates,t) ->
    grant_origin (raw ++ more) i = Some (id,b) /\ retired t id.
Proof.
  intros * Run i id b Hit Gone more updates t Next. split;[now apply origin_stable|].
  apply (number_update _ _ _ _ Run) in Next as (extra & _ & End).
  exact (retired_forever _ _ _ _ (origin_retired _ _ _ Run _ _ _ Hit Gone)
    (resolvable_replay _ _ _ (proj2 (number_checked _ _ _ _ End)))).
Qed.
