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
From CppL Require Import NativeKernelAddressImage.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Theorem identified_position : forall raw positions events ids, identify_owners raw positions = Some (events,ids) ->
  forall j i, nth_error positions j = Some i ->
  exists id b, nth_error ids j = Some id /\ nth_error events i = Some (GrantBlock id b) /\
    grant_origin raw i = Some (id,b).
Proof.
  intros * Known j i Pos. apply identify_parts in Known as [[h Read] Keys].
  destruct (owner_lookup _ _ _ Keys _ _ Pos) as (id & b & Num & Hit).
  exists id,b. exact (conj Num (conj (origin_issued _ _ _ Read _ _ _ Hit) Hit)).
Qed.

Theorem selected_position : forall raw positions events ids h selected extra,
  read_addresses raw = Some (events,h) -> owner_numbers raw positions = Some ids ->
  gather_grants ids (active h) = Some (selected,extra) ->
  forall j i, nth_error positions j = Some i ->
  exists id b, nth_error selected j = Some (id,b) /\
    grant_origin raw i = Some (id,b) /\ In (id,b) (active h).
Proof.
  intros * Read Keys Gather j i At.
  destruct (owner_lookup _ _ _ Keys _ _ At) as (id & b & Pos & Hit).
  destruct (gather_partition _ _ _ _ Gather) as (Names & Perm).
  rewrite <- Names,nth_error_map in Pos.
  destruct (nth_error selected j) as [[key c]|] eqn:Step;[|discriminate].
  injection Pos as ->.
  assert (Member : In (id,c) (active h)).
  { eapply Permutation_in;[exact (Permutation_sym Perm)|]. apply in_or_app.
    left. eapply nth_error_In. exact Step. }
  pose proof (live_origin_block _ _ _ Read _ _ _ Hit _ Member) as Eq.
  subst c. now exists id,b.
Qed.

Theorem image_position : forall E low under owners raw positions data im extra,
  address_image E low under owners raw positions data = Some (im,extra) ->
  forall j i, nth_error positions j = Some i ->
    exists id b events h, grant_origin raw i = Some (id,b) /\
      nth_error (allocations im) j = Some b /\
      read_addresses raw = Some (events,h) /\ nth_error events i = Some (GrantBlock id b) /\
      In (id,b) (active h) /\ survives id b events.
Proof.
  intros * Valid j i Pos.
  apply address_image_iff in Valid as (events & ids & Known & Record).
  apply identify_parts in Known as [[h Read] Keys].
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Record)
    as (t & selected & Run & Got & Eq & _).
  rewrite (proj1 (address_audit _ _ _ Read)) in Run. injection Run as <-.
  destruct (selected_position _ _ _ _ _ _ _ Read Keys Got j i Pos) as (id & b & At & Hit & Live).
  exists id,b,events,h. split;[assumption|]. split.
  - rewrite Eq. cbn [allocations]. now rewrite nth_error_map,At.
  - split;[assumption|]. split;[exact (origin_issued _ _ _ Read _ _ _ Hit)|].
    split;[assumption|]. now apply (proj1 (surviving_grants _ _ (proj1 (address_audit _ _ _ Read)) _ _)).
Qed.

Theorem image_position_count : forall E low under owners raw positions data im extra,
  address_image E low under owners raw positions data = Some (im,extra) ->
  length positions = length (allocations im).
Proof.
  intros * Valid.
  destruct (address_origin_image _ _ _ _ _ _ _ _ _ Valid)
    as (events & h & selected & _ & Gather & -> & _).
  pose proof (f_equal (@length nat) (proj1 (gather_partition _ _ _ _ Gather))) as Size.
  cbn [allocations]. rewrite !length_map in Size. now rewrite length_map.
Qed.

Theorem address_rejects_retired : forall E low under owners raw positions data events h,
  read_addresses raw = Some (events,h) ->
  forall i id b, In i positions -> grant_origin raw i = Some (id,b) -> retired h id ->
  address_image E low under owners raw positions data = None.
Proof.
  intros * Read i id b Member Orig Dead.
  destruct (address_image E low under owners raw positions data) as [[im extra]|] eqn:Valid;
    [|reflexivity].
  apply In_nth_error in Member as (j & Pos).
  destruct (image_position _ _ _ _ _ _ _ _ _ Valid _ _ Pos)
    as (key & c & log & t & Hit & _ & Run & _ & _ & Live).
  rewrite Read in Run. injection Run as <- <-. rewrite Orig in Hit. injection Hit as <- <-.
  exfalso. exact (proj1 (origin_survival _ _ _ Read _ _ _ Orig) Live Dead).
Qed.

Theorem expired_position_rejected : forall raw events h i id b,
  read_addresses raw = Some (events,h) -> grant_origin raw i = Some (id,b) ->
  ~ In (id,b) (active h) ->
  forall E low under owners positions data more, In i positions ->
  address_image E low under owners (raw ++ more) positions data = None.
Proof.
  intros * Read Orig Gone E low under owners positions data more Inside.
  destruct (read_addresses (raw ++ more)) as [[updates t]|] eqn:Next.
  - destruct (expired_origin _ _ _ Read _ _ _ Orig Gone _ _ _ Next) as [Hit Dead].
    exact (address_rejects_retired _ _ _ _ _ _ _ _ _ Next _ _ _ Inside Hit Dead).
  - unfold address_image,identify_owners. now rewrite Next.
Qed.
