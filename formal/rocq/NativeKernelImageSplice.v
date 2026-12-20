From Stdlib Require Import List Bool Arith Lia Permutation.
From CppL Require Import NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice.
Import ListNotations.

Lemma exclude_middle_blocks : forall xs ys zs,
  disjoint (xs ++ ys ++ zs) -> disjoint (xs ++ zs).
Proof.
  intros * [cs [P L]]. apply (drop_blocks ys). exists cs. split; [|exact L].
  eapply Permutation_trans; [|exact P].
  rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

Definition splice_image under before removed replacement im :=
  join_image (prefix_image under before im)
    (join_image replacement (suffix_image under removed (suffix_image under before im))).

Definition erase_image under before removed im :=
  join_image (prefix_image under before im)
    (suffix_image under removed (suffix_image under before im)).

Lemma split_allocations : forall under before removed im,
  allocations im =
  allocations (prefix_image under before im) ++
  allocations (subimage under before removed im) ++
  allocations (suffix_image under removed (suffix_image under before im)).
Proof.
  intros. unfold subimage, prefix_image, suffix_image. cbn [allocations].
  rewrite !firstn_skipn. reflexivity.
Qed.

Theorem image_erasure : forall E low under before removed after im,
  read_image E low under (before ++ removed ++ after) im = true ->
  read_image E low under (before ++ after) (erase_image under before removed im) = true.
Proof.
  intros * Read. apply image_cut in Read as [D [L Tail]].
  apply image_cut in Tail as [_ [_ R]]. unfold erase_image.
  apply (proj2 (read_join _ _ _ _ _ _ _ L R)).
  rewrite (split_allocations under before removed im) in D.
  eapply exclude_middle_blocks. exact D.
Qed.

Theorem image_replacement : forall E low under before removed after im added fresh,
  read_image E low under (before ++ removed ++ after) im = true ->
  read_image E low under added fresh = true ->
  (read_image E low under (before ++ added ++ after)
    (splice_image under before removed fresh im) = true <->
   disjoint (allocations (splice_image under before removed fresh im))).
Proof.
  intros * Read New. split.
  - intro R. apply image_cut in R as [D _]. exact D.
  - apply image_cut in Read as [_ [L Tail]]. apply image_cut in Tail as [_ [_ R]].
    unfold splice_image. cbn [join_image allocations]. intro D.
    assert (T := proj2 (read_join _ _ _ _ _ _ _ New R)
      (drop_blocks (allocations (prefix_image under before im)) _ D)).
    exact (proj2 (read_join _ _ _ _ _ _ _ L T) D).
Qed.

Theorem splice_readback : forall E low under before removed after im added fresh,
  read_image E low under (before ++ removed ++ after) im = true ->
  read_image E low under added fresh = true ->
  let out := splice_image under before removed fresh im in
  prefix_image under before out = prefix_image under before im /\
  subimage under before added out = fresh /\
  suffix_image under added (suffix_image under before out) =
    suffix_image under removed (suffix_image under before im).
Proof.
  intros * Read New. apply image_cut in Read as [_ [L _]].
  cbv zeta. unfold splice_image, subimage.
  destruct (image_boundaries _ _ _ _ _
    (join_image fresh (suffix_image under removed (suffix_image under before im))) L) as [P S].
  rewrite P, S. split; [reflexivity|]. now apply (image_boundaries E low).
Qed.
