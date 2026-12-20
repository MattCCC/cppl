From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Record slot_pool := Slots { occupied : grants; idle : list block }.
Definition empty_pool blocks := Slots [] blocks.
Definition pool_partition blocks pool :=
  Permutation (map snd (occupied pool) ++ idle pool) blocks.
Definition pool_keys pool := map fst (occupied pool).

(* The free list only contains the preselected slots. The original
   ticket number chooses what to close, even after address reuse. *)
Definition assign_slot pool event :=
  match event with
  | GrantBlock id _ =>
      match idle pool with
      | [] => None
      | b::tail => Some (GrantBlock id b, Slots ((id,b)::occupied pool) tail)
      end
  | DropBlock id _ =>
      match take_grant id (occupied pool) with
      | None => None
      | Some (b,leftover) => Some (DropBlock id (base b), Slots leftover (b::idle pool))
      end
  end.

Theorem initially_idle : forall blocks, pool_partition blocks (empty_pool blocks).
Proof. intros. apply Permutation_refl. Qed.

Theorem pool_total : forall blocks pool, pool_partition blocks pool ->
  length (occupied pool) + length (idle pool) = length blocks.
Proof.
  unfold pool_partition. intros * Part. apply Permutation_length in Part.
  now rewrite length_app,length_map in Part.
Qed.

Lemma use_head : forall blocks used b tail, pool_partition blocks (Slots used (b::tail)) ->
  forall id, pool_partition blocks (Slots ((id,b)::used) tail).
Proof.
  unfold pool_partition. cbn [occupied idle map snd app]. intros * Part id.
  exact (Permutation_trans (Permutation_middle _ _ _) Part).
Qed.

Lemma unused_head : forall blocks pool, pool_partition blocks pool ->
  forall id b rest, take_grant id (occupied pool) = Some (b,rest) ->
    pool_partition blocks (Slots rest (b::idle pool)).
Proof.
  unfold pool_partition. intros * Part id b rest Take.
  pose proof (Permutation_map (@snd nat block) (take_perm _ _ _ _ Take)) as Move.
  eapply Permutation_trans;[|exact Part].
  eapply Permutation_trans;[|apply Permutation_app_tail;apply Permutation_sym;exact Move].
  apply Permutation_sym. apply Permutation_middle.
Qed.

Theorem assigned_partition : forall blocks pool, pool_partition blocks pool ->
  forall event action post, assign_slot pool event = Some (action,post) ->
    pool_partition blocks post.
Proof.
  intros * Part [id b|id addr] action post Step.
  - destruct pool as [used [|slot tail]];[discriminate|].
    injection Step as <- <-. now apply use_head.
  - cbn [assign_slot] in Step.
    destruct (take_grant id (occupied pool)) as [[b rest]|] eqn:Take;[|discriminate].
    injection Step as <- <-. exact (unused_head _ _ Part _ _ _ Take).
Qed.

Theorem vacant_room : forall blocks reserve used b tail,
  disjoint (blocks ++ reserve) -> pool_partition blocks (Slots used (b::tail)) ->
  room_between b (map snd used ++ reserve) = true.
Proof.
  intros * Safe Part. pose proof (use_head _ _ _ _ Part 0) as Move.
  change (Permutation (b :: map snd used ++ tail) blocks) in Move.
  assert (Shuffle : Permutation (tail ++ b :: map snd used ++ reserve) (blocks ++ reserve)).
  { change (Permutation (tail ++ (b :: map snd used) ++ reserve) (blocks ++ reserve)).
    rewrite app_assoc. apply Permutation_app_tail.
    eapply Permutation_trans;[apply Permutation_app_comm|]. exact Move. }
  pose proof (proj2 (permute_scan _ _ Shuffle) Safe) as Sorted.
  apply drop_blocks in Sorted. apply scan_exact in Sorted.
  change (room_between b (map snd used ++ reserve) && scan_blocks (map snd used ++ reserve)
    = true) in Sorted.
  now apply andb_true_iff in Sorted as [? _].
Qed.
