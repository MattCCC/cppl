From Stdlib Require Import List Bool Arith Lia Permutation.
From CppL Require Import NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice.
Import ListNotations.

(* Include other owners sharing the memory image on both sides. *)
Lemma map_two_parts : forall E low under pre post o k t xs ys im,
  read_image E low under (pre ++ VMap o k t (xs ++ ys) :: post) im =
  read_image E low under ((pre ++ [VMap o k t xs]) ++ VMap o k t ys :: post) im.
Proof.
  intros. unfold read_image. rewrite !flat_map_app. cbn [flat_map].
  rewrite !app_nil_r, row_fields_app, row_storage_app, !app_assoc. reflexivity.
Qed.

Lemma map_three_parts : forall E low under pre post o k t xs mid ys im,
  read_image E low under (pre ++ VMap o k t (xs ++ mid ++ ys) :: post) im =
  read_image E low under
    ((pre ++ [VMap o k t xs]) ++ [VMap o k t mid] ++ VMap o k t ys :: post) im.
Proof.
  intros. rewrite map_two_parts, map_two_parts, <- app_assoc. reflexivity.
Qed.

Lemma rows_at_index : forall A i (xs : list A) x, nth_error xs i = Some x ->
  xs = firstn i xs ++ [x] ++ skipn (S i) xs.
Proof.
  intros * Get. rewrite app_assoc, <- (firstn_snoc _ _ _ _ Get).
  now rewrite firstn_skipn.
Qed.

Lemma map_cursor : forall E low under pre post o k t rows i im,
  read_image E low under (pre ++ VMap o k t rows :: post) im =
  read_image E low under
    ((pre ++ [VMap o k t (firstn i rows)]) ++ VMap o k t (skipn i rows) :: post) im.
Proof.
  intros. rewrite <- map_two_parts, firstn_skipn. reflexivity.
Qed.

Lemma map_hit : forall E low under pre post o k t rows i row im,
  nth_error rows i = Some row ->
  read_image E low under (pre ++ VMap o k t rows :: post) im =
  read_image E low under
    ((pre ++ [VMap o k t (firstn i rows)]) ++ [VMap o k t [row]] ++
      VMap o k t (skipn (S i) rows) :: post) im.
Proof.
  intros * Get. rewrite <- map_three_parts, <- (rows_at_index _ _ _ _ Get). reflexivity.
Qed.

Definition row_fragment under pre o k t rows i row im :=
  subimage under (pre ++ [VMap o k t (firstn i rows)]) [VMap o k t [row]] im.

Definition row_insert under pre o k t rows i fresh im :=
  splice_image under (pre ++ [VMap o k t (firstn i rows)]) [] fresh im.

Definition row_remove under pre o k t rows i row im :=
  erase_image under (pre ++ [VMap o k t (firstn i rows)]) [VMap o k t [row]] im.

Definition row_replace under pre o k t rows i row fresh im :=
  splice_image under (pre ++ [VMap o k t (firstn i rows)]) [VMap o k t [row]] fresh im.

Theorem row_read_at : forall E low under pre post o k t rows i row im,
  nth_error rows i = Some row ->
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  read_image E low under [VMap o k t [row]]
    (row_fragment under pre o k t rows i row im) = true.
Proof.
  intros * Get Read. rewrite (map_hit _ _ _ _ _ _ _ _ _ _ _ _ Get) in Read.
  eapply read_subimage. exact Read.
Qed.

Theorem erase_row_at : forall E low under pre post o k t rows i row im,
  nth_error rows i = Some row ->
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  read_image E low under (pre ++ VMap o k t (remove_at i rows) :: post)
    (row_remove under pre o k t rows i row im) = true.
Proof.
  intros * Get Read. rewrite (map_hit _ _ _ _ _ _ _ _ _ _ _ _ Get) in Read.
  unfold remove_at. rewrite map_two_parts. eapply image_erasure. exact Read.
Qed.

Theorem insert_row_at : forall E low under pre post o k t rows i row im fresh,
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  read_image E low under [VMap o k t [row]] fresh = true ->
  (read_image E low under (pre ++ VMap o k t (insert_at i row rows) :: post)
    (row_insert under pre o k t rows i fresh im) = true <->
   disjoint (allocations (row_insert under pre o k t rows i fresh im))).
Proof.
  intros * Read New. rewrite (map_cursor _ _ _ _ _ _ _ _ _ i) in Read.
  unfold insert_at, row_insert.
  change (row :: ?tail) with ([row] ++ tail).
  rewrite map_three_parts.
  eapply image_replacement; eassumption.
Qed.

Theorem replace_row_at : forall E low under pre post o k t rows i old row im fresh,
  nth_error rows i = Some old ->
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  read_image E low under [VMap o k t [row]] fresh = true ->
  (read_image E low under (pre ++ VMap o k t (replace_at i row rows) :: post)
    (row_replace under pre o k t rows i old fresh im) = true <->
   disjoint (allocations (row_replace under pre o k t rows i old fresh im))).
Proof.
  intros * Get Read New. rewrite (map_hit _ _ _ _ _ _ _ _ _ _ _ _ Get) in Read.
  unfold replace_at, row_replace.
  change (row :: ?tail) with ([row] ++ tail).
  rewrite map_three_parts.
  eapply image_replacement; eassumption.
Qed.
