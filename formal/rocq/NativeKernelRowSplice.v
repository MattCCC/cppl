From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices.
Import ListNotations.

(* Flattening the map in visitation order keeps the sizes of both children
   of each row. Neither the integer stream nor the block stream is indexed
   by the number of rows. *)
Lemma row_fields_app : forall under o k t xs ys,
  scalar_fields under (VMap o k t (xs ++ ys)) =
  scalar_fields under (VMap o k t xs) ++ scalar_fields under (VMap o k t ys).
Proof.
  intros *; induction xs as [|[a b] xs IH]; [reflexivity|].
  cbn [app scalar_fields] in *. rewrite IH, !app_assoc. reflexivity.
Qed.

Lemma row_storage_app : forall o k t xs ys,
  stored (VMap o k t (xs ++ ys)) =
  stored (VMap o k t xs) ++ stored (VMap o k t ys).
Proof.
  intros *; induction xs as [|[a b] xs IH]; [reflexivity|].
  cbn [app stored] in *. rewrite IH. cbn [app]. rewrite !app_assoc. reflexivity.
Qed.

Lemma read_row_app : forall E low under o k t xs ys im,
  read_image E low under [VMap o k t (xs ++ ys)] im =
  read_image E low under ([VMap o k t xs] ++ [VMap o k t ys]) im.
Proof.
  intros. unfold read_image. cbn [app flat_map].
  rewrite !app_nil_r, row_fields_app, row_storage_app. reflexivity.
Qed.

Theorem row_image_cut : forall E low under o k t xs ys im,
  read_image E low under [VMap o k t (xs ++ ys)] im = true <->
  disjoint (allocations im) /\
  read_image E low under [VMap o k t xs] (prefix_image under [VMap o k t xs] im) = true /\
  read_image E low under [VMap o k t ys] (suffix_image under [VMap o k t xs] im) = true.
Proof. intros. rewrite read_row_app. apply image_cut. Qed.

Theorem row_image_join : forall E low under o k t xs ys a b,
  read_image E low under [VMap o k t xs] a = true ->
  read_image E low under [VMap o k t ys] b = true ->
  (read_image E low under [VMap o k t (xs ++ ys)] (join_image a b) = true <->
   disjoint (allocations a ++ allocations b)).
Proof. intros * X Y. rewrite read_row_app. now apply read_join. Qed.

Lemma image_boundaries : forall E low under owners a b,
  read_image E low under owners a = true ->
  prefix_image under owners (join_image a b) = a /\
  suffix_image under owners (join_image a b) = b.
Proof.
  intros * X. destruct (image_lengths _ _ _ _ _ X) as [I B].
  unfold prefix_image, suffix_image, join_image. cbn [integers allocations].
  rewrite I, B, !firstn_app, !skipn_app, !Nat.sub_diag, !firstn_all, !skipn_all.
  cbn [firstn skipn app]. rewrite !app_nil_r. destruct a, b. split; reflexivity.
Qed.

Lemma image_join_assoc : forall a b c,
  join_image (join_image a b) c = join_image a (join_image b c).
Proof.
  intros. unfold join_image. cbn [integers allocations]. rewrite !app_assoc. reflexivity.
Qed.
