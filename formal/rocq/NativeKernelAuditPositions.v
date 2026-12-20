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
From CppL Require Import NativeKernelNodeNecessity.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


(* This direction works even when an address-only release would
   admit several live blocks. It starts with a checked ticket trace. *)
Theorem audited_position : forall events last, audit_events events = Some last ->
  forall i id b, nth_error events i = Some (GrantBlock id b) ->
  grant_origin (erase_tickets events) i = Some (id,b).
Proof.
  intros * Run i id b Pos.
  destruct (nth_error_split _ _ Pos) as (p & q & -> & Size).
  unfold audit_events in Run. apply replay_split in Run as (mid & First & Rest).
  cbn [replay_events] in Rest.
  destruct (arena_step mid (GrantBlock id b)) as [t|] eqn:Step;[|discriminate].
  apply permit_block in Step as [-> _].
  apply origin_parts. exists (erase_tickets p),(erase_tickets q).
  split;[unfold erase_tickets;now rewrite map_app|]. split.
  - unfold erase_tickets. rewrite length_map. lia.
  - rewrite count_projection. exact (serial_exact _ _ _ First).
Qed.

Theorem audited_origin : forall events last, audit_events events = Some last ->
  forall i id b, grant_origin (erase_tickets events) i = Some (id,b) ->
  nth_error events i = Some (GrantBlock id b).
Proof.
  intros * Run i id b Hit. pose proof Hit as H.
  unfold grant_origin,erase_tickets in H. rewrite nth_error_map in H.
  destruct (nth_error events i) as [[key c|key addr]|] eqn:Pos;try discriminate.
  rewrite (audited_position _ _ Run _ _ _ Pos) in Hit. injection Hit as -> ->. reflexivity.
Qed.

Theorem audited_live_source : forall events last, audit_events events = Some last ->
  forall id b, In (id,b) (active last) ->
  exists i, reserve_position (erase_tickets events) id = Some i /\
    nth_error events i = Some (GrantBlock id b).
Proof.
  intros * Run id b Live. destruct (acquired_block _ _ _ _ _ Run Live) as [Bad|Issued].
  - contradiction.
  - apply In_nth_error in Issued as [i Pos]. exists i. split;[|assumption].
    apply position_origin. exists b. exact (audited_position _ _ Run _ _ _ Pos).
Qed.

Theorem audit_owner_domain : forall events last, audit_events events = Some last ->
  forall ids selected extra, gather_grants ids (active last) = Some (selected,extra) ->
    exists positions, owner_numbers (erase_tickets events) positions = Some ids /\ NoDup positions.
Proof.
  intros * Run ids selected extra Got.
  pose proof (replay_preserves _ _ _ initial_ok Run) as OK.
  destruct (gather_partition _ _ _ _ Got) as (Keys & Perm).
  pose proof (Permutation_Forall (Permutation_map (@fst nat block) Perm) (proj1 OK)) as Fresh.
  rewrite map_app,Keys,(serial_exact _ _ _ Run) in Fresh.
  apply Forall_app in Fresh as [All _].
  assert (Range : Forall (fun id => id < reserve_count (erase_tickets events)) ids).
  { rewrite count_projection. exact All. }
  destruct (proj2 (owner_domain _ _) Range) as (positions & Hit).
  exists positions. split;[assumption|]. apply (proj2 (owner_distinct _ _ _ Hit)).
  pose proof (gathered_keys _ _ _ _ (proj1 (proj2 OK)) Got) as Unique.
  remember (map fst extra) as more. clear -Unique. induction ids as [|id ids IH];[constructor|].
  apply NoDup_cons_iff in Unique as [Fresh Tail]. constructor;[|now apply IH].
  intros Inside. apply Fresh. apply in_or_app. now left.
Qed.

Theorem image_positions_exist : forall E low under owners events ids data im extra,
  recorded_image E low under owners events ids data = Some (im,extra) ->
  exists positions, owner_numbers (erase_tickets events) positions = Some ids /\ NoDup positions.
Proof.
  intros * Valid. destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Valid)
    as (h & selected & Run & Got & _).
  exact (audit_owner_domain _ _ Run _ _ _ Got).
Qed.

Theorem audited_origin_value : forall events last, audit_events events = Some last ->
  forall i id b, grant_origin (erase_tickets events) i = Some (id,b) ->
  forall c, In (id,c) (active last) -> b = c.
Proof.
  intros * Run i id b Orig c Live.
  destruct (audited_live_source _ _ Run _ _ Live) as (j & _ & Pos).
  exact (proj2 (origin_unique _ _ _ _ _ _ Orig (audited_position _ _ Run _ _ _ Pos))).
Qed.
