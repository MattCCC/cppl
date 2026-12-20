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
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Theorem owner_ordinal : forall raw positions ids, owner_numbers raw positions = Some ids ->
  ids = map (ordinal raw) positions.
Proof.
  intros * Run. unfold owner_numbers in Run. apply translation_pair in Run.
  induction Run;[reflexivity|]. unfold origin_number,grant_origin in H.
  destruct (nth_error raw x) as [[b|addr]|];try discriminate.
  injection H as <-. cbn [map]. now f_equal.
Qed.

Theorem owner_lookup : forall raw positions ids, owner_numbers raw positions = Some ids ->
  forall j i, nth_error positions j = Some i ->
    exists id b, nth_error ids j = Some id /\ grant_origin raw i = Some (id,b).
Proof.
  intros * Run j i At. destruct (translation_index _ _ _ Run j i At) as (id & Pos & Match).
  apply origin_number_iff in Match. apply position_origin in Match as (b & Hit).
  now exists id,b.
Qed.

Theorem owner_source : forall raw positions ids, owner_numbers raw positions = Some ids ->
  forall j id, nth_error ids j = Some id ->
    exists i b, nth_error positions j = Some i /\ grant_origin raw i = Some (id,b).
Proof.
  intros * Run j id At. apply owner_inverse in Run.
  destruct (translation_index _ _ _ Run j id At) as (i & Pos & Match).
  apply position_origin in Match as (b & Hit). now exists i,b.
Qed.

Theorem owner_positions_unique : forall raw xs ys ids,
  owner_numbers raw xs = Some ids -> owner_numbers raw ys = Some ids -> xs = ys.
Proof. intros * A B. apply owner_inverse in A,B. congruence. Qed.

Theorem translation_distinct : forall f xs ys, translate_indices f xs = Some ys ->
  NoDup ys -> NoDup xs.
Proof.
  intros * Run. apply translation_pair in Run. induction Run;intros Unique;[constructor|].
  apply NoDup_cons_iff in Unique as [Fresh Rest]. constructor;[|now apply IHRun].
  intros Inside. apply translation_pair in Run.
  destruct (translation_member _ _ _ Run _ Inside) as (id & Live & Eq).
  apply Fresh. rewrite H in Eq. injection Eq as <-. assumption.
Qed.

Theorem owner_distinct : forall raw positions ids, owner_numbers raw positions = Some ids ->
  (NoDup positions <-> NoDup ids).
Proof.
  intros * Run. split.
  - exact (translation_distinct _ _ _ (proj1 (owner_inverse _ _ _) Run)).
  - exact (translation_distinct _ _ _ Run).
Qed.

Theorem gathered_positions : forall raw actions last, read_addresses raw = Some (actions,last) ->
  forall ids selected extra, gather_grants ids (active last) = Some (selected,extra) ->
    exists positions, owner_numbers raw positions = Some ids /\ NoDup positions.
Proof.
  intros * Read ids selected extra Got.
  pose proof (proj2 (address_audit _ _ _ Read)) as OK.
  destruct (gather_partition _ _ _ _ Got) as (Keys & Perm).
  pose proof (Permutation_Forall (Permutation_map (@fst nat block) Perm) (proj1 OK)) as Fresh.
  unfold fresh_keys in *. rewrite map_app,Keys,(address_count _ _ _ Read) in Fresh. apply Forall_app in Fresh as [All _].
  destruct (proj2 (owner_domain _ _) All) as (positions & Run).
  exists positions. split;[assumption|]. apply (proj2 (owner_distinct _ _ _ Run)).
  pose proof (gathered_keys _ _ _ _ (proj1 (proj2 OK)) Got) as Distinct.
  remember (map fst extra) as more. clear -Distinct. induction ids as [|id ids IH];[constructor|].
  apply NoDup_cons_iff in Distinct as [Fresh Tail]. constructor;[|now apply IH].
  intros Inside. apply Fresh. apply in_or_app. now left.
Qed.

Theorem recorded_positions : forall E low under owners actions ids data im extra,
  recorded_image E low under owners actions ids data = Some (im,extra) ->
  Forall nonempty_grant actions ->
  exists h positions, read_addresses (erase_tickets actions) = Some (actions,h) /\
    owner_numbers (erase_tickets actions) positions = Some ids /\ NoDup positions.
Proof.
  intros * Image All.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Image) as (h & selected & Run & Got & _).
  pose proof (recover_audit _ _ All Run) as Read.
  destruct (gathered_positions _ _ _ Read _ _ _ Got) as (positions & Hit & Unique).
  now exists h,positions.
Qed.
