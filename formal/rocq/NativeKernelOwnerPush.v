From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxHeapLogic NativeCxxLogic NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking NativeKernelFirstRow NativeKernelRowPacking
  NativeKernelRowStorage NativeKernelRowAssembly
  NativeKernelAssemblyShape NativeKernelPayloadSplit NativeKernelRowCopy
  NativeKernelArgumentImage NativeKernelArgumentSlices NativeKernelStackOwners.
Import ListNotations.

(* When with_cell enters the continuation, the new cell comes first in
   both streams. Recompute the old borrow against that extended image. *)
Lemma tail_image_app : forall under xs ys im,
  suffix_image under (xs ++ ys) im =
  suffix_image under ys (suffix_image under xs im).
Proof.
  intros. unfold suffix_image, scalar_count, block_count.
  cbn [allocations integers]. rewrite !flat_map_app, !length_app, !skipn_skipn.
  f_equal; f_equal; lia.
Qed.

Lemma prior_subimage : forall E low under vals added pre owners im,
  read_image E low under vals added = true ->
  subimage under (vals ++ pre) owners (join_image added im) = subimage under pre owners im.
Proof.
  intros * New. unfold subimage. rewrite tail_image_app.
  now rewrite (proj2 (image_boundaries _ _ _ _ _ im New)).
Qed.

Lemma borrow_below : forall under V n p im value src,
  below n V -> borrowed_image under V p im = Some (value,src) -> root p < n.
Proof.
  intros * B Get. unfold borrowed_image in Get.
  destruct (lookup (root p) V) as [c|] eqn:L; [|discriminate].
  eapply lookup_below; eassumption.
Qed.

Theorem prior_borrow : forall E low under V n p im v added,
  below n V -> root p < n -> read_image E low under [v] added = true ->
  borrowed_image under ((n,Cell 0 v)::V) p (join_image added im) = borrowed_image under V p im.
Proof.
  intros * B Lt New. unfold borrowed_image. cbn [lookup before_cell].
  rewrite (proj2 (Nat.eqb_neq (root p) n) ltac:(lia)).
  destruct (lookup (root p) V) as [c|]; [|reflexivity].
  cbn [contents]. pose proof (prior_subimage E low under [v] added (before_cell (root p) V) [contents c] im New) as Eq.
  cbn [app] in Eq. rewrite Eq.
  reflexivity.
Qed.

Theorem push_owner_image : forall E low under V args n im v added,
  read_image E low under (owners_of V args) im = true ->
  read_image E low under [v] added = true ->
  disjoint (allocations added ++ allocations im) ->
  read_image E low under (owners_of ((n,Cell 0 v)::V) args) (join_image added im) = true.
Proof.
  intros * Old New D. exact (proj2 (read_join _ _ _ _ _ _ _ New Old) D).
Qed.

Theorem release_owner_image : forall E low under V args n im v added,
  read_image E low under (owners_of ((n,Cell 0 v)::V) args) (join_image added im) = true ->
  read_image E low under [v] added = true ->
  suffix_image under [v] (join_image added im) = im /\
  read_image E low under (owners_of V args) im = true.
Proof.
  intros * R New. change (read_image E low under ([v] ++ owners_of V args) (join_image added im) = true) in R.
  apply image_cut in R as [_ [_ Tail]]. pose proof (proj2 (image_boundaries _ _ _ _ _ im New)) as Eq.
  rewrite Eq in Tail. auto.
Qed.
