From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch.
Import ListNotations.

Definition node_payload b payload :=
  Image (integers payload) (b :: allocations payload).

(* The row stores the integers of the key and mapped object in that
   order, with exactly one additional allocation ahead of both objects. *)
Lemma row_payload_exact : forall E low under o k t x y b payload,
  read_image E low under [VMap o k t [(x,y)]] (node_payload b payload) = true <->
  read_image E low under [x;y] payload = true /\
  room_between b (allocations payload) = true /\ houses E (Row k t) b.
Proof.
  intros. rewrite <- houses_exact. unfold read_image, node_payload.
  cbn [allocations integers flat_map stored scalar_fields app scan_blocks matches].
  rewrite !app_nil_r, !andb_true_iff. tauto.
Qed.

Lemma row_has_node : forall E low under o k t x y im,
  read_image E low under [VMap o k t [(x,y)]] im = true ->
  exists b payload, im = node_payload b payload /\
    read_image E low under [x;y] payload = true /\
    room_between b (allocations payload) = true /\ houses E (Row k t) b.
Proof.
  intros * Read. destruct im as [fs [|b rest]].
  - unfold read_image in Read. cbn [allocations flat_map stored app matches] in Read.
    now rewrite andb_false_r in Read.
  - exists b, (Image fs rest). split; [reflexivity|].
    exact (proj1 (row_payload_exact E low under o k t x y b (Image fs rest)) Read).
Qed.

Lemma available_splits : forall E k t xs ys p,
  available E k t (xs ++ ys) p =
    (available E k t xs p && forallb (separate (candidate (node_request E) p)) ys).
Proof. intros. unfold available. rewrite forallb_app, andb_assoc. reflexivity. Qed.

Lemma available_room : forall E k t bs p, available E k t bs p = true ->
  room_between (candidate (node_request E) p) bs = true.
Proof.
  intros * A. unfold available in A. rewrite !andb_true_iff in A.
  destruct A as [[[[Bytes Lo] Hi] Align] Gaps].
  unfold room_between. rewrite !andb_true_iff. cbn [candidate base extent].
  repeat split; try assumption.
  - apply Z.leb_le. apply Z.leb_le in Bytes. pose proof (node_bytes E k t). lia.
  - apply Z.leb_le. apply object_bounded.
Qed.

(* Object layout and map layout are independent parameters on a platform.
   State exactly the size and divisibility facts sufficient for this bridge. *)
Definition covers_row E k t :=
  (row_size E k t <= bytes (node_request E))%Z /\
  (row_alignment E k t | aligned (node_request E))%Z.

Lemma available_houses : forall E k t bs p, covers_row E k t ->
  available E k t bs p = true -> houses E (Row k t) (candidate (node_request E) p).
Proof.
  intros * [Size Alignment] A. unfold available in A. rewrite !andb_true_iff in A.
  destruct A as [[_ Mod] _]. apply Z.eqb_eq in Mod.
  split; [exact Size|]. split; [right|exact I].
  eapply Z.divide_trans; [exact Alignment|]. cbn [candidate base].
  apply Z.mod_divide; [pose proof (node_alignment E); lia|exact Mod].
Qed.

Definition reserved_payload E address payload :=
  node_payload (candidate (node_request E) address) payload.

Theorem reserved_row : forall E low under o k t x y payload live p,
  covers_row E k t ->
  read_image E low under [x;y] payload = true ->
  clears_blocks (allocations payload) live = true ->
  available E k t (allocations payload ++ live) p = true ->
  read_image E low under [VMap o k t [(x,y)]] (reserved_payload E p payload) = true /\
  clears_blocks (allocations (reserved_payload E p payload)) live = true.
Proof.
  intros * C Read Cl A. rewrite available_splits, andb_true_iff in A.
  destruct A as [A Free]. split.
  - apply row_payload_exact. split; [exact Read|]. split.
    + exact (available_room _ _ _ _ _ A).
    + exact (available_houses _ _ _ _ _ C A).
  - unfold reserved_payload, node_payload, clears_blocks in *.
    cbn [allocations forallb]. now rewrite Free, Cl.
Qed.

Theorem seek_row_insert : forall E low under pre post o k t rows i x y im payload p,
  covers_row E k t ->
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  read_image E low under [x;y] payload = true ->
  clears_blocks (allocations payload) (allocations im) = true ->
  seek_node E k t (allocations payload ++ allocations im) = Some p ->
  read_image E low under (pre ++ VMap o k t (insert_at i (x,y) rows) :: post)
    (row_insert under pre o k t rows i (reserved_payload E p payload) im) = true.
Proof.
  intros * C R P Cl S.
  destruct (reserved_row E low under o k t x y payload _ _ C P Cl
    (seek_sound _ _ _ _ _ S)) as [New Fresh].
  exact (proj2 (insertion_clearance _ _ _ _ _ _ _ _ _ _ _ _ _ R New) Fresh).
Qed.

Theorem seek_row_replace : forall E low under pre post o k t rows i old x y im payload p,
  let residual := row_remove under pre o k t rows i old im in
  nth_error rows i = Some old -> covers_row E k t ->
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  read_image E low under [x;y] payload = true ->
  clears_blocks (allocations payload) (allocations residual) = true ->
  seek_node E k t (allocations payload ++ allocations residual) = Some p ->
  read_image E low under (pre ++ VMap o k t (replace_at i (x,y) rows) :: post)
    (row_replace under pre o k t rows i old (reserved_payload E p payload) im) = true.
Proof.
  cbv zeta. intros * Get C R P Cl S.
  destruct (reserved_row E low under o k t x y payload _ _ C P Cl
    (seek_sound _ _ _ _ _ S)) as [New Fresh].
  exact (proj2 (replacement_clearance _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get R New) Fresh).
Qed.
