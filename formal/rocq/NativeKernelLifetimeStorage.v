(* Invert a read using only positions in the original history. *)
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
From CppL Require Import NativeKernelLifetimeSource.
From CppL Require Import NativeKernelOriginProtection NativeKernelLifetimeImage.
From CppL Require Import NativeKernelLifetimeRelease.
From CppL Require Import NativeKernelLifetimeOwners.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Lemma lifetime_fresh : forall raw events h, audit_lifetimes raw = Some (events,h) ->
  NoDup (map fst (active h)).
Proof.
  intros * Run. destruct (lifetime_projection _ _ _ Run) as [_ Log].
  exact (proj1 (proj2 (audited_arena _ _ Log))).
Qed.

Lemma selection_distinct : forall raw positions events h ids selected extra,
  audit_lifetimes raw = Some (events,h) ->
  owner_numbers (strip_origins raw) positions = Some ids ->
  gather_grants ids (active h) = Some (selected,extra) -> NoDup positions.
Proof.
  intros * Run Keys Gather. apply (proj2 (owner_distinct _ _ _ Keys)).
  pose proof (gathered_keys _ _ _ _ (lifetime_fresh _ _ _ Run) Gather) as Clean.
  clear -Clean. induction ids as [|i rest IH]; [constructor|].
  inversion Clean as [|? ? Fresh Nd]. constructor.
  - intro Hit. apply Fresh. apply in_or_app. now left.
  - now apply IH.
Qed.

Theorem lifetime_selection : forall raw events h, audit_lifetimes raw = Some (events,h) ->
  forall positions selected,
  (exists ids extra, owner_numbers (strip_origins raw) positions = Some ids /\
    gather_grants ids (active h) = Some (selected,extra)) <->
  NoDup positions /\ active_owners raw positions selected.
Proof.
  intros * Run *. split.
  - intros (ids & extra & Keys & Gather).
    split; [exact (selection_distinct _ _ _ _ _ _ _ Run Keys Gather)|].
    apply (active_owners_exact _ _ _ Run). split.
    + now rewrite (proj1 (gather_partition _ _ _ _ Gather)).
    + exact (selected_included _ _ _ _ Gather).
  - intros [Distinct Picks].
    apply (active_owners_exact _ _ _ Run) in Picks as [Keys Inside].
    apply (owner_distinct _ _ _ Keys) in Distinct.
    destruct (gather_included _ _ (lifetime_fresh _ _ _ Run) Distinct Inside) as [extra Hit].
    now exists (map fst selected), extra.
Qed.

Theorem lifetime_storage_witness : forall E low under owners raw positions data im extra,
  lifetime_image E low under owners raw positions data = Some (im,extra) ->
  exists events h selected, audit_lifetimes raw = Some (events,h) /\
    NoDup positions /\ active_owners raw positions selected /\
    im = Image data (map snd selected) /\ read_image E low under owners im = true /\
    Permutation (active h) (selected ++ extra).
Proof.
  intros * Good. apply lifetime_image_exact in Good as (events & ids & Label & Read).
  apply label_parts in Label as [[h Run] Keys].
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Read)
    as (t & selected & Log & Gather & Eq & Valid & _).
  pose proof (proj2 (lifetime_projection _ _ _ Run)) as Same.
  rewrite Same in Log. injection Log as <-.
  assert (Claim : NoDup positions /\ active_owners raw positions selected).
  { apply (lifetime_selection _ _ _ Run). now exists ids,extra. }
  exists events,h,selected. split; [exact Run|].
  exact (conj (proj1 Claim) (conj (proj2 Claim)
    (conj Eq (conj Valid (proj2 (gather_partition _ _ _ _ Gather)))))).
Qed.

Theorem lifetime_storage_exact : forall E low under owners raw positions data im,
  (exists extra, lifetime_image E low under owners raw positions data = Some (im,extra)) <->
  exists events h selected, audit_lifetimes raw = Some (events,h) /\
    NoDup positions /\ active_owners raw positions selected /\
    im = Image data (map snd selected) /\ read_image E low under owners im = true.
Proof.
  intros. split.
  - intros [extra Hit].
    destruct (lifetime_storage_witness _ _ _ _ _ _ _ _ _ Hit)
      as (events & h & selected & Run & Distinct & Live & Eq & Valid & _).
    now exists events,h,selected.
  - intros (events & h & selected & Run & Distinct & Live & -> & Valid).
    destruct (proj2 (lifetime_selection _ _ _ Run positions selected) (conj Distinct Live))
      as (ids & extra & Keys & Gather).
    exists extra. apply lifetime_image_exact. exists events,ids. split.
    + apply label_parts. split; [now exists h|exact Keys].
    + exact (recorded_complete _ _ _ _ _ _ _ _ _ _
        (proj2 (lifetime_projection _ _ _ Run)) Gather Valid).
Qed.

Theorem repeated_owner_rejected : forall E low under owners raw positions data,
  ~ NoDup positions -> lifetime_image E low under owners raw positions data = None.
Proof.
  intros * Repeated. destruct (lifetime_image E low under owners raw positions data)
    as [[im extra]|] eqn:Read; [|reflexivity].
  destruct (lifetime_storage_witness _ _ _ _ _ _ _ _ _ Read)
    as (events & h & selected & _ & Distinct & _). contradiction.
Qed.

Theorem returned_owner_rejected : forall E low under owners raw positions data i addr,
  In i positions -> In (ReturnFrom i addr) raw ->
  lifetime_image E low under owners raw positions data = None.
Proof.
  intros * Hit Dead. destruct (lifetime_image E low under owners raw positions data)
    as [[im extra]|] eqn:Read; [|reflexivity].
  destruct (lifetime_storage_witness _ _ _ _ _ _ _ _ _ Read)
    as (events & h & selected & _ & _ & Picks & _).
  exfalso. clear -Hit Dead Picks. induction Picks as [|j g js gs [_ Live] Rest IH].
  - contradiction.
  - destruct Hit as [->|H]; [exact (Live _ Dead)|now apply IH].
Qed.
