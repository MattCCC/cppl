(* The two parts of an ownership image can be cut at different
   offsets. An owner may contribute many scalar fields and no blocks,
   or a block with no scalar fields. Retain the actual data in each. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import NativeCxxValue NativeCxxRepresentation NativeKernelMemoryImage
  NativeKernelImageStorage NativeKernelOwnerStorage.
Import ListNotations.
Local Open Scope nat_scope.

Lemma match_cut : forall A B (test : A -> B -> bool) xs ys zs,
  matches test (xs ++ ys) zs = true <->
  matches test xs (firstn (length xs) zs) = true /\
  matches test ys (skipn (length xs) zs) = true.
Proof.
  intros A B test xs. induction xs as [|x xs IH]; intros ys [|z zs];
    cbn [app matches length firstn skipn].
  - tauto.
  - tauto.
  - split; [discriminate|intros [H _]; discriminate].
  - rewrite !andb_true_iff, IH. tauto.
Qed.

Definition scalar_count under owners := length (flat_map (scalar_fields under) owners).
Definition block_count owners := length (flat_map stored owners).

Definition prefix_image under owners im :=
  Image (firstn (scalar_count under owners) (integers im))
    (firstn (block_count owners) (allocations im)).
Definition suffix_image under owners im :=
  Image (skipn (scalar_count under owners) (integers im))
    (skipn (block_count owners) (allocations im)).
Definition join_image left right :=
  Image (integers left ++ integers right) (allocations left ++ allocations right).

Lemma rejoin_image : forall under owners im,
  join_image (prefix_image under owners im) (suffix_image under owners im) = im.
Proof.
  intros under owners [data bs]. unfold join_image, prefix_image, suffix_image.
  cbn [integers allocations]. now rewrite !firstn_skipn.
Qed.

Lemma disjoint_cut : forall n bs,
  disjoint bs -> disjoint (firstn n bs) /\ disjoint (skipn n bs).
Proof.
  intros n bs D. split.
  - apply (middle_blocks [] _ (skipn n bs)). cbn [app]. now rewrite firstn_skipn.
  - apply (drop_blocks (firstn n bs)). now rewrite firstn_skipn.
Qed.

Theorem image_cut : forall E low under xs ys im,
  read_image E low under (xs ++ ys) im = true <->
  disjoint (allocations im) /\
  read_image E low under xs (prefix_image under xs im) = true /\
  read_image E low under ys (suffix_image under xs im) = true.
Proof.
  intros E low under xs ys im.
  unfold read_image, prefix_image, suffix_image, scalar_count, block_count.
  cbn [integers allocations]. rewrite !flat_map_app, !andb_true_iff, !scan_exact.
  rewrite !match_cut. split.
  - intros [[Bytes D] Blocks].
    destruct (disjoint_cut (length (flat_map stored xs)) _ D). tauto.
  - tauto.
Qed.

Definition subimage under pre owners im :=
  prefix_image under owners (suffix_image under pre im).

Theorem read_subimage : forall E low under pre owners post im,
  read_image E low under (pre ++ owners ++ post) im = true ->
  read_image E low under owners (subimage under pre owners im) = true.
Proof.
  intros * Read. apply image_cut in Read as [_ [_ Tail]].
  apply image_cut in Tail as [_ [Here _]]. exact Here.
Qed.

Lemma matches_length : forall A B (test : A -> B -> bool) xs ys,
  matches test xs ys = true -> length xs = length ys.
Proof.
  intros A B test xs. induction xs as [|x xs IH]; intros [|y ys] H;
    cbn [matches] in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as [_ Tail]. exact (f_equal S (IH _ Tail)).
Qed.

Theorem image_lengths : forall E low under owners im,
  read_image E low under owners im = true ->
  scalar_count under owners = length (integers im) /\
  block_count owners = length (allocations im).
Proof.
  intros * Read. unfold read_image in Read. rewrite !andb_true_iff in Read.
  destruct Read as [[Data _] Blocks].
  exact (conj (matches_length _ _ _ _ _ Data) (matches_length _ _ _ _ _ Blocks)).
Qed.

Theorem read_join : forall E low under xs ys a b,
  read_image E low under xs a = true -> read_image E low under ys b = true ->
  (read_image E low under (xs ++ ys) (join_image a b) = true <->
   disjoint (allocations a ++ allocations b)).
Proof.
  intros * X Y. destruct (image_lengths _ _ _ _ _ X) as [I B].
  rewrite image_cut. unfold prefix_image, suffix_image, join_image. cbn [integers allocations].
  rewrite I, B, !firstn_app, !skipn_app, !Nat.sub_diag, !firstn_all, !skipn_all.
  cbn [firstn skipn app]. rewrite !app_nil_r. destruct a as [ia ba], b as [ib bb]. cbn [integers allocations]. tauto.
Qed.
