From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation.
Import ListNotations.

Local Open Scope Z_scope.

Definition joint_alignment E k t :=
  Z.lcm (aligned (node_request E)) (row_alignment E k t).

Lemma entry_alignment : forall E k t, 0 < row_alignment E k t.
Proof.
  intros. destruct (row_aligned E k t) as [a [N Eq]].
  rewrite Eq. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma joint_positive : forall E k t, 0 < joint_alignment E k t.
Proof.
  intros. unfold joint_alignment. pose proof (entry_alignment E k t).
  pose proof (node_alignment E).
  pose proof (Z.lcm_nonneg (aligned (node_request E)) (row_alignment E k t)).
  pose proof (Z.lcm_eq_0 (aligned (node_request E)) (row_alignment E k t)). lia.
Qed.

Lemma joint_divides : forall E k t p,
  (joint_alignment E k t | p) <->
  (aligned (node_request E) | p) /\ (row_alignment E k t | p).
Proof.
  intros. apply Z.lcm_divide_iff.
Qed.

Definition row_available E k t bs p :=
  available E k t bs p && houses_test E (Row k t) (candidate (node_request E) p).

Lemma row_placement : forall E k t bs p,
  row_available E k t bs p = true <->
  node_members E k t <= bytes (node_request E) /\
  row_size E k t <= bytes (node_request E) /\
  0 <= p /\ p + bytes (node_request E) <= size_max + 1 /\
  (joint_alignment E k t | p) /\
  forallb (separate (candidate (node_request E) p)) bs = true.
Proof.
  intros. unfold row_available, available. rewrite !andb_true_iff, houses_exact.
  unfold houses. cbn [takes alignment_of candidate base extent].
  rewrite !Z.leb_le, Z.eqb_eq, Z.mod_divide, joint_divides.
  - pose proof (row_positive E k t). assert (row_size E k t <> 0) by lia. tauto.
  - pose proof (node_alignment E). lia.
Qed.

Definition row_starts E k t bs :=
  map (fun x => align_up x (joint_alignment E k t)) (boundaries bs).

Lemma row_search_bound : forall E k t bs,
  length (row_starts E k t bs) = S (length bs).
Proof. intros. unfold row_starts, boundaries. rewrite length_map. cbn. now rewrite length_map. Qed.

Theorem row_start_suffices : forall E k t bs p,
  row_available E k t bs p = true ->
  exists q, In q (row_starts E k t bs) /\ q <= p /\ row_available E k t bs q = true.
Proof.
  intros * Av. apply row_placement in Av as [M [Sz [Lo [Hi [Align Gaps]]]]].
  destruct (predecessor_boundary bs p Lo) as (x & Start & Range & Max).
  pose (q := align_up x (joint_alignment E k t)).
  pose proof (joint_positive E k t) as Pos.
  destruct (align_up_spec x _ Pos) as [X D].
  assert (Le : q <= p) by (apply least_alignment; [exact Pos|lia|exact Align]).
  exists q. split; [unfold row_starts; apply in_map_iff; exists x; auto|].
  split; [exact Le|]. apply row_placement. split; [exact M|]. split; [exact Sz|].
  split; [unfold q; lia|]. split; [lia|]. split; [exact D|].
  apply forallb_forall. intros b H. apply forallb_forall with (x:=b) in Gaps; [|exact H].
  unfold separate in *. cbn [candidate base extent] in Gaps |- *.
  apply orb_true_iff in Gaps as [Left|Right]; apply orb_true_iff.
  - left. apply Z.leb_le in Left. apply Z.leb_le. lia.
  - right. apply Z.leb_le in Right. specialize (Max b H Right).
    unfold block_end in Max. apply Z.leb_le. unfold q. lia.
Qed.

Definition seek_row E k t bs :=
  find (row_available E k t bs) (row_starts E k t bs).

Theorem seek_row_sound : forall E k t bs p, seek_row E k t bs = Some p ->
  row_available E k t bs p = true.
Proof. intros * S. unfold seek_row in S. now apply find_some in S as [_ S]. Qed.

Theorem seek_row_exhausted : forall E k t bs, seek_row E k t bs = None <->
  forall p, row_available E k t bs p = false.
Proof.
  intros. split.
  - unfold seek_row. intros No p. destruct (row_available E k t bs p) eqn:A; [|reflexivity].
    destruct (row_start_suffices _ _ _ _ _ A) as [q [Q [_ Yes]]].
    pose proof (find_none _ _ No _ Q). congruence.
  - intro No. destruct (seek_row E k t bs) as [p|] eqn:S; [|reflexivity].
    apply seek_row_sound in S. now rewrite No in S.
Qed.

Theorem row_too_wide : forall E k t bs,
  bytes (node_request E) < row_size E k t -> seek_row E k t bs = None.
Proof.
  intros * W. apply seek_row_exhausted. intro p.
  destruct (row_available E k t bs p) eqn:A; [|reflexivity].
  apply row_placement in A. lia.
Qed.

Theorem members_too_wide : forall E k t bs,
  bytes (node_request E) < node_members E k t -> seek_row E k t bs = None.
Proof.
  intros * W. apply seek_row_exhausted. intro p.
  destruct (row_available E k t bs p) eqn:A; [|reflexivity].
  apply row_placement in A. lia.
Qed.
