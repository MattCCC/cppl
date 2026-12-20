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
From CppL Require Import NativeKernelImagePositions.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Theorem owner_update : forall raw positions events ids, identify_owners raw positions = Some (events,ids) ->
  forall more updates t, read_addresses (raw ++ more) = Some (events ++ updates,t) ->
    identify_owners (raw ++ more) positions = Some (events ++ updates,ids).
Proof.
  intros * Known more updates t Read. apply identify_parts in Known as [_ Keys].
  unfold identify_owners. now rewrite Read,(owner_extension _ _ _ Keys).
Qed.

Theorem address_extend : forall raw positions events ids h,
  read_addresses raw = Some (events,h) -> owner_numbers raw positions = Some ids ->
  forall more updates t, number_log h more = Some (updates,t) ->
  forall E low under owners data,
  address_image E low under owners (raw ++ more) positions data =
    recorded_image E low under owners (events ++ updates) ids data.
Proof.
  intros * Read Keys more updates t Run E low under owners data.
  assert (Next : read_addresses (raw ++ more) = Some (events ++ updates,t))
    by exact (number_append _ _ _ _ Read _ _ _ Run).
  unfold address_image,identify_owners. now rewrite Next,(owner_extension _ _ _ Keys).
Qed.

Theorem image_identified : forall E low under owners raw positions data im extra,
  address_image E low under owners raw positions data = Some (im,extra) ->
  exists events ids h, read_addresses raw = Some (events,h) /\
    owner_numbers raw positions = Some ids /\
    recorded_image E low under owners events ids data = Some (im,extra).
Proof.
  intros * Hit. apply address_image_iff in Hit as (events & ids & Known & Record).
  apply identify_parts in Known as [[h Read] Keys]. now exists events,ids,h.
Qed.

Theorem address_image_after : forall E low under owners raw positions data im extra,
  address_image E low under owners raw positions data = Some (im,extra) ->
  forall more,
  (exists other, address_image E low under owners (raw ++ more) positions data = Some (im,other)) <->
  exists events h updates t, read_addresses raw = Some (events,h) /\
    number_log h more = Some (updates,t) /\ Forall (keeps (map (ordinal raw) positions)) updates.
Proof.
  intros * Hit more.
  destruct (image_identified _ _ _ _ _ _ _ _ _ Hit) as (events & ids & h & Read & Keys & Record).
  rewrite <- (owner_ordinal _ _ _ Keys).
  split.
  - intros (other & After).
    destruct (image_identified _ _ _ _ _ _ _ _ _ After) as (full & fresh & t & Next & _ & _).
    apply (number_update _ _ _ _ Read) in Next as (updates & -> & End).
    rewrite (address_extend _ _ _ _ _ Read Keys _ _ _ End) in After.
    exists events,h,updates,t. split;[assumption|]. split;[assumption|].
    exact (recorded_prefix _ _ _ _ _ _ _ _ _ _ After).
  - intros (xs & start & updates & t & First & End & Safe).
    rewrite Read in First. injection First as <- <-.
    rewrite (address_extend _ _ _ _ _ Read Keys _ _ _ End).
    pose proof (proj1 (address_audit _ _ _ (number_append _ _ _ _ Read _ _ _ End))) as Valid.
    exact (proj1 (recorded_after _ _ _ _ _ _ _ _ _ _ _ Record Valid) Safe).
Qed.

Theorem address_image_stable : forall E low under owners raw positions data im extra,
  address_image E low under owners raw positions data = Some (im,extra) ->
  forall more changed other,
  address_image E low under owners (raw ++ more) positions data = Some (changed,other) ->
  im = changed.
Proof.
  intros * Hit more changed other After.
  destruct (image_identified _ _ _ _ _ _ _ _ _ Hit) as (events & ids & h & Read & Keys & Record).
  destruct (image_identified _ _ _ _ _ _ _ _ _ After) as (full & fresh & t & Next & _ & _).
  apply (number_update _ _ _ _ Read) in Next as (updates & -> & End).
  rewrite (address_extend _ _ _ _ _ Read Keys _ _ _ End) in After.
  exact (proj1 (image_snapshot _ _ _ _ _ _ _ _ _ _ _ _ Record After)).
Qed.

Theorem selected_release_fatal : forall raw positions events ids h,
  read_addresses raw = Some (events,h) -> owner_numbers raw positions = Some ids ->
  forall more updates t, number_log h more = Some (updates,t) ->
  forall id addr, In id ids -> In (DropBlock id addr) updates ->
  forall E low under owners data,
    address_image E low under owners (raw ++ more) positions data = None.
Proof.
  intros * Read Keys more updates t End id addr Selected Released E low under owners data.
  rewrite (address_extend _ _ _ _ _ Read Keys _ _ _ End).
  eapply reject_released;eassumption.
Qed.
