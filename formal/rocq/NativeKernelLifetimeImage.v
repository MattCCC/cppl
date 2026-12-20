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
From CppL Require Import NativeKernelAddressImage.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Definition label_owners raw positions :=
  match audit_lifetimes raw, owner_numbers (strip_origins raw) positions with
  | Some (events,_),Some ids => Some (events,ids)
  | _,_ => None
  end.

Definition lifetime_image E low under owners raw positions data :=
  match label_owners raw positions with
  | Some (events,ids) => recorded_image E low under owners events ids data
  | None => None
  end.

Theorem label_parts : forall raw positions events ids,
  label_owners raw positions = Some (events,ids) <->
  (exists h, audit_lifetimes raw = Some (events,h)) /\
    owner_numbers (strip_origins raw) positions = Some ids.
Proof.
  unfold label_owners. intros. split.
  - destruct (audit_lifetimes raw) as [[actions last]|];[|discriminate].
    destruct (owner_numbers (strip_origins raw) positions) as [nums|];[|discriminate].
    intros Eq. injection Eq as <- <-. split;[now exists last|reflexivity].
  - intros [[h ->] ->]. reflexivity.
Qed.

Theorem labeled_unique : forall raw pos other indices events ids,
  label_owners raw pos = Some (events,ids) ->
  label_owners other indices = Some (events,ids) ->
  raw = other /\ pos = indices.
Proof.
  intros * One Two. apply label_parts in One as [[h Log] Keys].
  apply label_parts in Two as [[t More] Numbers].
  apply lifetime_audit in Log as [A _]. apply lifetime_audit in More as [B _].
  assert (Eq : raw = other) by congruence. subst other.
  exact (conj eq_refl (owner_positions_unique _ _ _ _ Keys Numbers)).
Qed.

Theorem lifetime_image_exact : forall E low under owners raw positions data im extra,
  lifetime_image E low under owners raw positions data = Some (im,extra) <->
  exists events ids, label_owners raw positions = Some (events,ids) /\
    recorded_image E low under owners events ids data = Some (im,extra).
Proof.
  unfold lifetime_image. intros. split.
  - destruct (label_owners raw positions) as [[events ids]|];[|discriminate].
    intros Hit. now exists events,ids.
  - intros (events & ids & -> & Hit). assumption.
Qed.

Theorem lifetime_image_complete : forall E low under owners events ids data im extra,
  recorded_image E low under owners events ids data = Some (im,extra) ->
  exists raw positions, label_owners raw positions = Some (events,ids) /\
    NoDup positions /\
    lifetime_image E low under owners raw positions data = Some (im,extra).
Proof.
  intros * Valid.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Valid) as (h & selected & Run & _).
  destruct (audit_has_origins _ _ Run) as (raw & Names & _).
  destruct (image_positions_exist _ _ _ _ _ _ _ _ _ Valid) as (positions & Hit & Unique).
  rewrite (erase_translated _ _ _ Names) in Hit.
  assert (Found : label_owners raw positions = Some (events,ids)).
  { apply label_parts. split;[|assumption]. exists h. now apply lifetimes_exact. }
  exists raw,positions. split;[assumption|]. split;[assumption|].
  unfold lifetime_image. now rewrite Found.
Qed.

Theorem lifetime_image_native : forall E low under owners raw positions data im extra,
  lifetime_image E low under owners raw positions data = Some (im,extra) ->
  native E low under owners.
Proof.
  intros * Hit. apply lifetime_image_exact in Hit as (events & ids & _ & Image).
  exact (recorded_native _ _ _ _ _ _ _ _ _ Image).
Qed.

Theorem lifetime_unambiguous : forall raw events h,
  audit_lifetimes raw = Some (events,h) -> Forall positive_event (strip_origins raw) ->
  forall positions, label_owners raw positions = identify_owners (strip_origins raw) positions.
Proof.
  intros * Run Pos positions. apply lifetimes_exact in Run as [Names Valid].
  unfold label_owners,identify_owners.
  rewrite (positive_tags _ _ _ Names Valid Pos).
  assert (Step : audit_lifetimes raw = Some (events,h)) by now apply lifetimes_exact.
  now rewrite Step.
Qed.

Theorem lifetime_image_positive : forall raw events h,
  audit_lifetimes raw = Some (events,h) -> Forall positive_event (strip_origins raw) ->
  forall E low under owners positions data,
  lifetime_image E low under owners raw positions data =
  address_image E low under owners (strip_origins raw) positions data.
Proof.
  intros * Run Pos E low under owners positions data.
  unfold lifetime_image,address_image. now rewrite (lifetime_unambiguous _ _ _ Run Pos).
Qed.
