From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch.
Import ListNotations.

(* Include the new child allocations in the search as well as every
   surviving allocation in the caller's image. *)
Definition row_grant E low under k t x y payload live :=
  if read_image E low under [x;y] payload && clears_blocks (allocations payload) live
  then seek_row E k t (allocations payload ++ live)
  else None.

Definition legal_row E low under k t x y payload live p :=
  read_image E low under [x;y] payload = true /\
  clears_blocks (allocations payload) live = true /\
  row_available E k t (allocations payload ++ live) p = true.

Lemma row_grant_legal : forall E low under k t x y payload live p,
  row_grant E low under k t x y payload live = Some p ->
  legal_row E low under k t x y payload live p.
Proof.
  intros * G. unfold row_grant in G. destruct (_ && _) eqn:T; [|discriminate].
  apply andb_true_iff in T. apply seek_row_sound in G. unfold legal_row. tauto.
Qed.

Theorem row_grant_refusal : forall E low under k t x y payload live,
  row_grant E low under k t x y payload live = None <->
  forall p, ~ legal_row E low under k t x y payload live p.
Proof.
  intros. split.
  - intros No p [Read [Clear Fits]]. unfold row_grant in No.
    rewrite Read, Clear in No. cbn [andb] in No. rewrite seek_row_exhausted in No.
    specialize (No p). congruence.
  - intros No. destruct (row_grant E low under k t x y payload live) as [p|] eqn:G.
    + exfalso. apply (No p). now apply row_grant_legal.
    + reflexivity.
Qed.

Lemma legal_row_image : forall E low under o k t x y payload live p,
  legal_row E low under k t x y payload live p ->
  read_image E low under [VMap o k t [(x,y)]] (reserved_payload E p payload) = true /\
  clears_blocks (allocations (reserved_payload E p payload)) live = true.
Proof.
  intros * [Read [Clear Fits]]. unfold row_available in Fits.
  rewrite andb_true_iff, available_splits, andb_true_iff, houses_exact in Fits.
  destruct Fits as [[A Free] House]. split.
  - apply row_payload_exact. split; [exact Read|]. split; [|exact House].
    exact (available_room _ _ _ _ _ A).
  - unfold reserved_payload, node_payload, clears_blocks in *.
    cbn [allocations forallb]. now rewrite Free, Clear.
Qed.

Theorem row_grant_insert : forall E low under pre post o k t rows i x y im payload p,
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  row_grant E low under k t x y payload (allocations im) = Some p ->
  read_image E low under (pre ++ VMap o k t (insert_at i (x,y) rows) :: post)
    (row_insert under pre o k t rows i (reserved_payload E p payload) im) = true.
Proof.
  intros * R G. apply row_grant_legal in G.
  destruct (legal_row_image _ _ _ o _ _ _ _ _ _ _ G) as [New Fresh].
  exact (proj2 (insertion_clearance _ _ _ _ _ _ _ _ _ _ _ _ _ R New) Fresh).
Qed.

Theorem row_grant_replace : forall E low under pre post o k t rows i old x y im payload p,
  nth_error rows i = Some old ->
  read_image E low under (pre ++ VMap o k t rows :: post) im = true ->
  row_grant E low under k t x y payload
    (allocations (row_remove under pre o k t rows i old im)) = Some p ->
  read_image E low under (pre ++ VMap o k t (replace_at i (x,y) rows) :: post)
    (row_replace under pre o k t rows i old (reserved_payload E p payload) im) = true.
Proof.
  intros * Get Read G. apply row_grant_legal in G.
  destruct (legal_row_image _ _ _ o _ _ _ _ _ _ _ G) as [New Fresh].
  exact (proj2 (replacement_clearance _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Read New) Fresh).
Qed.

Lemma compatible_row_test : forall E k t live p,
  covers_row E k t -> row_available E k t live p = available E k t live p.
Proof.
  intros * C. unfold row_available. destruct (available E k t live p) eqn:A; [|reflexivity].
  pose proof (proj2 (houses_exact _ _ _) (available_houses _ _ _ _ _ C A)) as H. now rewrite H.
Qed.

Theorem compatible_exhaustion : forall E k t live,
  covers_row E k t -> (seek_row E k t live = None <-> seek_node E k t live = None).
Proof.
  intros * C. rewrite seek_row_exhausted, seek_exhausted.
  split; intros H p; specialize (H p); now rewrite (compatible_row_test _ _ _ _ _ C) in *.
Qed.
