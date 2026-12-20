From Stdlib Require Import List Bool Arith Lia Permutation.
From CppL Require Import NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation.
Import ListNotations.

(* Scan just the cross product. Each individual image has already passed
   its own scan, including bounds and pairwise separation. *)
Definition clears_blocks fresh live :=
  forallb (fun b => forallb (separate b) live) fresh.

Lemma clears_app : forall fresh xs ys,
  clears_blocks fresh (xs ++ ys) =
  (clears_blocks fresh xs && clears_blocks fresh ys).
Proof.
  induction fresh as [|b bs IH]; intros; [reflexivity|].
  unfold clears_blocks in *. cbn [forallb]. rewrite forallb_app, IH.
  destruct (forallb (separate b) xs), (forallb (separate b) ys);
    simpl; now rewrite ?andb_false_r.
Qed.

Lemma scan_append : forall fresh live,
  scan_blocks (fresh ++ live) =
  (scan_blocks fresh && scan_blocks live && clears_blocks fresh live).
Proof.
  induction fresh as [|b bs IH]; intros.
  - unfold clears_blocks. cbn [app scan_blocks forallb]. now rewrite andb_true_r.
  - cbn [app scan_blocks]. rewrite IH.
    replace (room_between b (bs ++ live)) with
      (room_between b bs && forallb (separate b) live)
      by (unfold room_between; rewrite forallb_app, !andb_assoc; reflexivity).
    change (clears_blocks (b::bs) live) with
      (forallb (separate b) live && clears_blocks bs live).
    destruct (room_between b bs), (forallb (separate b) live),
      (scan_blocks bs), (scan_blocks live), (clears_blocks bs live); reflexivity.
Qed.

Lemma cleared_join : forall fresh live,
  disjoint fresh -> disjoint live ->
  (disjoint (fresh ++ live) <-> clears_blocks fresh live = true).
Proof.
  intros * F L. rewrite <- scan_exact in *.
  rewrite scan_append, F, L. reflexivity.
Qed.

Lemma permute_scan : forall a b, Permutation a b -> (disjoint a <-> disjoint b).
Proof.
  intros * P. split; intros [c [Q L]]; exists c; split; try assumption.
  - eapply Permutation_trans; [symmetry; exact P|exact Q].
  - eapply Permutation_trans; [exact P|exact Q].
Qed.

Lemma splice_allocations : forall under before removed fresh im,
  Permutation (allocations (splice_image under before removed fresh im))
    (allocations fresh ++ allocations (erase_image under before removed im)).
Proof.
  intros. unfold splice_image, erase_image. cbn [join_image allocations].
  rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

Lemma empty_release : forall under before im, erase_image under before [] im = im.
Proof.
  intros. unfold erase_image. assert (S : forall x, suffix_image under [] x = x) by (intros [fs bs]; reflexivity).
  rewrite S. apply rejoin_image.
Qed.

Theorem splice_clearance : forall E low under before removed after im added fresh,
  read_image E low under (before ++ removed ++ after) im = true ->
  read_image E low under added fresh = true ->
  (read_image E low under (before ++ added ++ after)
    (splice_image under before removed fresh im) = true <->
   clears_blocks (allocations fresh) (allocations (erase_image under before removed im)) = true).
Proof.
  intros * Read New. rewrite (image_replacement _ _ _ _ _ _ _ _ _ Read New).
  rewrite (permute_scan _ _ (splice_allocations _ _ _ _ _)).
  apply cleared_join.
  - exact (proj1 (proj2 (image_storage _ _ _ _ _ New))).
  - exact (proj1 (proj2 (image_storage _ _ _ _ _ (image_erasure _ _ _ _ _ _ _ Read)))).
Qed.

Theorem insertion_clearance : forall E low under pre post o k t rows i row im fresh,
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  read_image E low under [VMap o k t [row]] fresh = true ->
  (read_image E low under (pre ++ VMap o k t (insert_at i row rows) :: post)
    (row_insert under pre o k t rows i fresh im) = true <->
   clears_blocks (allocations fresh) (allocations im) = true).
Proof.
  intros * Read New. rewrite (insert_row_at _ _ _ _ _ _ _ _ _ _ _ _ _ Read New).
  unfold row_insert. rewrite (permute_scan _ _ (splice_allocations _ _ _ _ _)), empty_release.
  apply cleared_join; [exact (proj1 (proj2 (image_storage _ _ _ _ _ New)))|exact (proj1 (proj2 (image_storage _ _ _ _ _ Read)))].
Qed.

Theorem replacement_clearance : forall E low under pre post o k t rows i old row im fresh,
  nth_error rows i = Some old ->
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  read_image E low under [VMap o k t [row]] fresh = true ->
  (read_image E low under (pre ++ VMap o k t (replace_at i row rows) :: post)
    (row_replace under pre o k t rows i old fresh im) = true <->
   clears_blocks (allocations fresh) (allocations (row_remove under pre o k t rows i old im)) = true).
Proof.
  intros * Get Read New. rewrite (replace_row_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Read New).
  unfold row_replace. rewrite (permute_scan _ _ (splice_allocations _ _ _ _ _)).
  apply cleared_join.
  - exact (proj1 (proj2 (image_storage _ _ _ _ _ New))).
  - exact (proj1 (proj2 (image_storage _ _ _ _ _ (erase_row_at _ _ _ _ _ _ _ _ _ _ _ _ Get Read)))).
Qed.
