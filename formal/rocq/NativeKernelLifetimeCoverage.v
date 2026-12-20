(* The residual ledger is precisely the set of unclaimed live origins. *)
From Stdlib Require Import List Bool ZArith Lia Permutation PeanoNat.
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
From CppL Require Import NativeKernelLifetimeSource.
From CppL Require Import NativeKernelOriginProtection NativeKernelLifetimeImage.
From CppL Require Import NativeKernelLifetimeRelease.
From CppL Require Import NativeKernelLifetimeOwners NativeKernelLifetimeStorage.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Definition all_live_owners raw positions :=
  forall i g, grant_origin (strip_origins raw) i = Some g ->
    unreturned raw i -> In i positions.

Theorem owner_coverage : forall raw events h positions selected,
  audit_lifetimes raw = Some (events,h) ->
  active_owners raw positions selected ->
  (all_live_owners raw positions <-> incl (active h) selected).
Proof.
  intros * Run Picks. split.
  - intros All [id b] Live.
    apply (unreturned_exact _ _ _ Run) in Live as (i & At & Open).
    apply (proj1 (active_owner_member _ _ _ Picks _ _ At)). exact (All _ _ At Open).
  - intros Covered i [id b] At Open.
    apply (proj2 (active_owner_member _ _ _ Picks _ _ At)).
    apply Covered. exact (proj1 (unreturned_live _ _ _ Run _ _ _ At) Open).
Qed.

Theorem owner_permutation : forall raw events h positions selected,
  audit_lifetimes raw = Some (events,h) ->
  active_owners raw positions selected ->
  (Permutation (active h) selected <-> NoDup positions /\ all_live_owners raw positions).
Proof.
  intros * Run Picks.
  rewrite (owner_coverage _ _ _ _ _ Run Picks),
    (owner_distinct _ _ _ (active_owner_numbers _ _ _ Picks)).
  pose proof (lifetime_fresh _ _ _ Run) as Fresh. split.
  - intro Perm. split.
    + eapply Permutation_NoDup; [exact (Permutation_map fst Perm)|exact Fresh].
    + intros g Hit. exact (Permutation_in _ Perm Hit).
  - intros [Distinct Covered]. apply NoDup_Permutation.
    + exact (NoDup_map_inv fst _ Fresh).
    + exact (NoDup_map_inv fst _ Distinct).
    + intro g. split; [apply Covered|].
      exact (active_owner_inclusion _ _ _ Run _ _ Picks g).
Qed.

Theorem lifetime_ledger : forall raw events h positions ids selected,
  audit_lifetimes raw = Some (events,h) ->
  owner_numbers (strip_origins raw) positions = Some ids ->
  (complete_ledger events ids = Some selected <->
    active_owners raw positions selected /\ NoDup positions /\ all_live_owners raw positions).
Proof.
  intros * Run Keys. pose proof (proj2 (lifetime_projection _ _ _ Run)) as Log.
  unfold complete_ledger. rewrite Log,(exhaustive_iff _ _ _ (lifetime_fresh _ _ _ Run)).
  split.
  - intros [Names Perm].
    assert (Picks : active_owners raw positions selected).
    { apply (active_owners_exact _ _ _ Run). split; [now rewrite Names|].
      intros g Hit. exact (Permutation_in _ (Permutation_sym Perm) Hit). }
    exact (conj Picks (proj1 (owner_permutation _ _ _ _ _ Run Picks) Perm)).
  - intros [Picks Full]. split.
    + pose proof (active_owner_numbers _ _ _ Picks). congruence.
    + exact (proj2 (owner_permutation _ _ _ _ _ Run Picks) Full).
Qed.

Theorem residual_origin : forall raw events h positions ids selected extra,
  audit_lifetimes raw = Some (events,h) ->
  owner_numbers (strip_origins raw) positions = Some ids ->
  gather_grants ids (active h) = Some (selected,extra) ->
  forall id b, In (id,b) extra <->
    exists i, grant_origin (strip_origins raw) i = Some (id,b) /\
      unreturned raw i /\ ~ In i positions.
Proof.
  intros * Run Keys Gather id b.
  assert (Claim : NoDup positions /\ active_owners raw positions selected).
  { apply (lifetime_selection _ _ _ Run). now exists ids,extra. }
  destruct Claim as [_ Picks]. pose proof (proj2 (gather_partition _ _ _ _ Gather)) as Perm.
  split.
  - intro Hit. assert (Live : In (id,b) (active h)).
    { eapply Permutation_in; [exact (Permutation_sym Perm)|]. apply in_or_app. now right. }
    apply (unreturned_exact _ _ _ Run) in Live as (i & At & Open).
    exists i. split; [exact At|]. split; [exact Open|].
    intro Member. apply (proj1 (active_owner_member _ _ _ Picks _ _ At)) in Member.
    exact (separate_owners _ _ _ _ _ (proj2 (lifetime_projection _ _ _ Run))
      Gather _ _ _ Member Hit).
  - intros (i & At & Open & Miss).
    pose proof (proj1 (unreturned_live _ _ _ Run _ _ _ At) Open) as Live.
    pose proof (Permutation_in _ Perm Live) as Both. apply in_app_or in Both as [Owned|Free].
    + exfalso. apply Miss. exact (proj2 (active_owner_member _ _ _ Picks _ _ At) Owned).
    + exact Free.
Qed.

Theorem lifetime_image_residual : forall E low under owners raw positions data im extra,
  lifetime_image E low under owners raw positions data = Some (im,extra) ->
  forall id b, In (id,b) extra <->
    exists i, grant_origin (strip_origins raw) i = Some (id,b) /\
      unreturned raw i /\ ~ In i positions.
Proof.
  intros * Image. apply lifetime_image_exact in Image as (events & ids & Label & Read).
  apply label_parts in Label as [[h Run] Keys].
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Read)
    as (t & selected & Log & Gather & _).
  rewrite (proj2 (lifetime_projection _ _ _ Run)) in Log. injection Log as <-.
  exact (residual_origin _ _ _ _ _ _ _ Run Keys Gather).
Qed.

Theorem lifetime_image_exhausts : forall E low under owners raw positions data im extra,
  lifetime_image E low under owners raw positions data = Some (im,extra) ->
  (extra = [] <-> all_live_owners raw positions).
Proof.
  intros * Read. pose proof (lifetime_image_residual _ _ _ _ _ _ _ _ _ Read) as Residual.
  split.
  - intros Empty i [id b] At Open.
    destruct (in_dec Nat.eq_dec i positions) as [Hit|Miss]; [exact Hit|].
    assert (Found : In (id,b) extra).
    { apply Residual. now exists i. }
    now rewrite Empty in Found.
  - intros All. destruct extra as [|[id b] rest]; [reflexivity|].
    assert (Hit : In (id,b) ((id,b)::rest)) by now left.
    apply Residual in Hit as (i & At & Open & Miss).
    exfalso. exact (Miss (All _ _ At Open)).
Qed.
