From Stdlib Require Import List Bool Arith Lia Permutation.
From CppL Require Import NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageRollback.
Import ListNotations.

Theorem inserted_fragment : forall E low under pre post o k t rows i im row fresh,
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  i <= length rows -> read_image E low under [VMap o k t [row]] fresh = true ->
  row_fragment under pre o k t (insert_at i row rows) i row
    (row_insert under pre o k t rows i fresh im) = fresh.
Proof.
  intros * Read Le New. unfold row_fragment, row_insert, insert_at.
  rewrite cursor_prefix by assumption.
  pose proof Read as R. rewrite (map_cursor _ _ _ _ _ _ _ _ _ i) in R.
  exact (proj1 (proj2 (splice_readback E low under (pre ++ [VMap o k t (firstn i rows)]) [] (VMap o k t (skipn i rows) :: post) im _ _ R New))).
Qed.

Theorem undo_row_insert : forall E low under pre post o k t rows i im row fresh,
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  i <= length rows -> read_image E low under [VMap o k t [row]] fresh = true ->
  row_remove under pre o k t (insert_at i row rows) i row
    (row_insert under pre o k t rows i fresh im) = im.
Proof.
  intros * Read Le New. unfold row_remove, row_insert, insert_at.
  rewrite cursor_prefix by assumption.
  pose proof Read as R. rewrite (map_cursor _ _ _ _ _ _ _ _ _ i) in R.
  rewrite (splice_cancel E low under (pre ++ [VMap o k t (firstn i rows)]) [] (VMap o k t (skipn i rows) :: post) im _ _ R New).
  unfold erase_image. rewrite suffix_empty. apply rejoin_image.
Qed.

Theorem undo_row_remove : forall E low under pre post o k t rows i im row,
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  nth_error rows i = Some row ->
  row_insert under pre o k t (remove_at i rows) i
    (row_fragment under pre o k t rows i row im)
    (row_remove under pre o k t rows i row im) = im.
Proof.
  intros * Read Get. unfold row_remove, row_insert, row_fragment, remove_at.
  assert (Lt : i < length rows) by (apply nth_error_Some; congruence).
  rewrite cursor_prefix by lia.
  pose proof Read as R. rewrite (map_hit _ _ _ _ _ _ _ _ _ _ _ _ Get) in R.
  exact (erase_restore _ _ _ _ _ _ _ R).
Qed.

Theorem replaced_fragment : forall E low under pre post o k t rows i im old row fresh,
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  nth_error rows i = Some old -> read_image E low under [VMap o k t [row]] fresh = true ->
  row_fragment under pre o k t (replace_at i row rows) i row
    (row_replace under pre o k t rows i old fresh im) = fresh.
Proof.
  intros * Read Get New. unfold row_fragment, row_replace, replace_at.
  assert (Lt : i < length rows) by (apply nth_error_Some; congruence).
  rewrite cursor_prefix by lia.
  pose proof Read as R. rewrite (map_hit _ _ _ _ _ _ _ _ _ _ _ _ Get) in R.
  exact (proj1 (proj2 (splice_readback _ _ _ _ _ _ _ _ _ R New))).
Qed.

Theorem undo_row_replace : forall E low under pre post o k t rows i im old row fresh,
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  nth_error rows i = Some old -> read_image E low under [VMap o k t [row]] fresh = true ->
  row_replace under pre o k t (replace_at i row rows) i row
    (row_fragment under pre o k t rows i old im)
    (row_replace under pre o k t rows i old fresh im) = im.
Proof.
  intros * Read Get New. unfold row_fragment, row_replace, replace_at.
  assert (Lt : i < length rows) by (apply nth_error_Some; congruence).
  rewrite cursor_prefix by lia.
  pose proof Read as R. rewrite (map_hit _ _ _ _ _ _ _ _ _ _ _ _ Get) in R.
  exact (splice_restore _ _ _ _ _ _ _ _ _ R New).
Qed.

Theorem erase_replaced_row : forall E low under pre post o k t rows i im old row fresh,
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  nth_error rows i = Some old -> read_image E low under [VMap o k t [row]] fresh = true ->
  row_remove under pre o k t (replace_at i row rows) i row
    (row_replace under pre o k t rows i old fresh im) =
  row_remove under pre o k t rows i old im.
Proof.
  intros * Read Get New. unfold row_remove, row_replace, replace_at.
  assert (Lt : i < length rows) by (apply nth_error_Some; congruence).
  rewrite cursor_prefix by lia.
  pose proof Read as R. rewrite (map_hit _ _ _ _ _ _ _ _ _ _ _ _ Get) in R.
  exact (splice_cancel _ _ _ _ _ _ _ _ _ R New).
Qed.
