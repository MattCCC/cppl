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
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


(* positions name the original reserve events in owner traversal
   order, not the most recent grants with matching addresses. *)
Definition identify_owners raw positions :=
  match read_addresses raw, owner_numbers raw positions with
  | Some (events,_), Some ids => Some (events,ids)
  | _,_ => None
  end.

Definition address_image E low under owners raw positions data :=
  match identify_owners raw positions with
  | Some (events,ids) => recorded_image E low under owners events ids data
  | None => None
  end.

Theorem identify_parts : forall raw positions events ids,
  identify_owners raw positions = Some (events,ids) <->
  (exists h, read_addresses raw = Some (events,h)) /\ owner_numbers raw positions = Some ids.
Proof.
  unfold identify_owners. intros. split.
  - destruct (read_addresses raw) as [[actions h]|] eqn:Read;[|discriminate].
    destruct (owner_numbers raw positions) as [nums|] eqn:Ids;[|discriminate].
    intros Hit. injection Hit as <- <-. split;[now exists h|reflexivity].
  - intros [[h ->] ->]. reflexivity.
Qed.

Theorem address_image_iff : forall E low under owners raw positions data im extra,
  address_image E low under owners raw positions data = Some (im,extra) <->
  exists events ids, identify_owners raw positions = Some (events,ids) /\
    recorded_image E low under owners events ids data = Some (im,extra).
Proof.
  unfold address_image. intros. split.
  - destruct (identify_owners raw positions) as [[events ids]|];[|discriminate].
    intros Hit. now exists events,ids.
  - intros (events & ids & -> & Hit). assumption.
Qed.

Theorem address_image_native : forall E low under owners raw positions data im extra,
  address_image E low under owners raw positions data = Some (im,extra) ->
  native E low under owners.
Proof.
  intros * Run. apply address_image_iff in Run as (events & ids & _ & Image).
  exact (recorded_native _ _ _ _ _ _ _ _ _ Image).
Qed.

Theorem project_image : forall E low under owners events ids data im extra,
  recorded_image E low under owners events ids data = Some (im,extra) ->
  Forall nonempty_grant events ->
  exists positions, NoDup positions /\
    identify_owners (erase_tickets events) positions = Some (events,ids) /\
    address_image E low under owners (erase_tickets events) positions data = Some (im,extra).
Proof.
  intros * Image All.
  destruct (recorded_positions _ _ _ _ _ _ _ _ _ Image All) as (h & positions & Run & Keys & Fresh).
  assert (Found : identify_owners (erase_tickets events) positions = Some (events,ids)).
  { unfold identify_owners. now rewrite Run,Keys. }
  exists positions. split;[assumption|]. split;[assumption|].
  unfold address_image. now rewrite Found.
Qed.

Theorem address_origin_image : forall E low under owners raw positions data im extra,
  address_image E low under owners raw positions data = Some (im,extra) ->
  exists events h selected,
    read_addresses raw = Some (events,h) /\
    gather_grants (map (ordinal raw) positions) (active h) = Some (selected,extra) /\
    im = Image data (map snd selected) /\
    NoDup positions /\ disjoint (allocations im ++ map snd extra).
Proof.
  intros * Hit. apply address_image_iff in Hit as (events & ids & Known & Record).
  apply identify_parts in Known as [[h Read] Keys].
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Record)
    as (t & selected & Run & Got & Eq & _ & Safe).
  rewrite (proj1 (address_audit _ _ _ Read)) in Run. injection Run as <-.
  destruct (gathered_positions _ _ _ Read _ _ _ Got) as (other & Same & Distinct).
  rewrite (owner_positions_unique _ _ _ _ Same Keys) in Distinct.
  rewrite (owner_ordinal _ _ _ Keys) in Got.
  exists events,h,selected. exact (conj Read (conj Got (conj Eq (conj Distinct Safe)))).
Qed.

Theorem duplicate_positions : forall E low under owners raw positions data,
  ~ NoDup positions -> address_image E low under owners raw positions data = None.
Proof.
  intros * Dup. destruct (address_image E low under owners raw positions data) as [[im extra]|] eqn:Hit;
    [|reflexivity].
  destruct (address_origin_image _ _ _ _ _ _ _ _ _ Hit) as (? & ? & ? & _ & _ & _ & Unique & _).
  contradiction.
Qed.

Theorem position_required : forall E low under owners raw positions data im extra,
  address_image E low under owners raw positions data = Some (im,extra) ->
  forall i, In i positions -> exists b, nth_error raw i = Some (ReserveAt b).
Proof.
  intros * Hit i Inside.
  apply address_image_iff in Hit as (events & ids & Known & _).
  apply identify_parts in Known as [_ Keys].
  destruct (translation_member _ _ _ Keys _ Inside) as (id & _ & Number).
  unfold origin_number,grant_origin in Number.
  destruct (nth_error raw i) as [[b|addr]|];try discriminate. now exists b.
Qed.
