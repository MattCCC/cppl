From Stdlib Require Import List Bool Arith Lia Permutation.
From CppL Require Import NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice NativeKernelRowFrame.
Import ListNotations.

(* Byte-for-byte identities, including the original block order. The new
   payload may have a different size from its predecessor in both streams. *)
Lemma splice_same : forall under before removed im,
  splice_image under before removed (subimage under before removed im) im = im.
Proof.
  intros. unfold splice_image, subimage. rewrite !rejoin_image. reflexivity.
Qed.

Lemma splice_cancel : forall E low under before removed after im added fresh,
  read_image E low under (before ++ removed ++ after) im = true ->
  read_image E low under added fresh = true ->
  erase_image under before added (splice_image under before removed fresh im) =
  erase_image under before removed im.
Proof.
  intros * Read New.
  destruct (splice_readback _ _ _ _ _ _ _ _ _ Read New) as [P [_ S]].
  unfold erase_image. now rewrite S, P.
Qed.

Lemma splice_overwrite : forall E low under before removed after im added fresh later,
  read_image E low under (before ++ removed ++ after) im = true ->
  read_image E low under added fresh = true ->
  splice_image under before added later (splice_image under before removed fresh im) =
  splice_image under before removed later im.
Proof.
  intros * Read New.
  destruct (splice_readback _ _ _ _ _ _ _ _ _ Read New) as [P [_ S]].
  unfold splice_image at 1. rewrite S, P. reflexivity.
Qed.

Lemma splice_restore : forall E low under before removed after im added fresh,
  read_image E low under (before ++ removed ++ after) im = true ->
  read_image E low under added fresh = true ->
  splice_image under before added (subimage under before removed im)
    (splice_image under before removed fresh im) = im.
Proof.
  intros * Read New. rewrite (splice_overwrite _ _ _ _ _ _ _ _ _ _ Read New).
  apply splice_same.
Qed.

Lemma suffix_empty : forall under im, suffix_image under [] im = im.
Proof. intros under [fs bs]. reflexivity. Qed.

Lemma erase_restore : forall E low under before removed after im,
  read_image E low under (before ++ removed ++ after) im = true ->
  splice_image under before [] (subimage under before removed im)
    (erase_image under before removed im) = im.
Proof.
  intros * Read. apply image_cut in Read as [_ [L _]].
  destruct (image_boundaries _ _ _ _ _
    (suffix_image under removed (suffix_image under before im)) L) as [P S].
  unfold splice_image, erase_image. rewrite suffix_empty, S, P.
  apply splice_same.
Qed.

Lemma cursor_prefix : forall A i (xs tail : list A),
  i <= length xs -> firstn i (firstn i xs ++ tail) = firstn i xs.
Proof.
  intros * Le. rewrite firstn_app, length_firstn, firstn_firstn.
  replace (i - Nat.min i (length xs)) with 0 by lia.
  cbn [firstn]. rewrite app_nil_r, Nat.min_id. reflexivity.
Qed.

Lemma undo_insert_at : forall A i (row : A) rows,
  i <= length rows -> remove_at i (insert_at i row rows) = rows.
Proof.
  intros * Le. unfold remove_at, insert_at. rewrite cursor_prefix by assumption.
  rewrite skipn_app, length_firstn.
  replace (S i - Nat.min i (length rows)) with 1 by lia.
  rewrite skipn_all2 by (rewrite length_firstn; lia).
  cbn [skipn app]. apply firstn_skipn.
Qed.

Lemma undo_remove_at : forall A i (row : A) rows,
  nth_error rows i = Some row -> insert_at i row (remove_at i rows) = rows.
Proof.
  intros * Get. assert (Lt : i < length rows) by (apply nth_error_Some; congruence).
  unfold insert_at, remove_at. rewrite cursor_prefix by lia.
  rewrite skipn_app, length_firstn.
  replace (i - Nat.min i (length rows)) with 0 by lia.
  rewrite skipn_all2 by (rewrite length_firstn; lia).
  cbn [skipn app]. symmetry. exact (rows_at_index _ _ _ _ Get).
Qed.
