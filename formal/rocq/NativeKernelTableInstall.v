From Stdlib Require Import List ZArith Bool Lia Sorting.Sorted.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeKernelOrderedTable
  NativeWideFrame NativeWideSubtract NativeX86Wide NativeX86Linear NativeKernelSysvEncoding
  NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch NativeKernelWalkRowFrame.
From CppL Require Import NativeKernelTableWords.
Import ListNotations.
Local Open Scope Z_scope.

Theorem install_valid : forall m d, data_words m -> legal_node d -> data_words (install m d).
Proof.
  intros * W (E & K & V & L & R & U & H). unfold install.
  repeat apply put_words; try assumption.
  - apply half_valid;[apply W|exact K].
  - apply lower_word_valid.
  - apply upper_word_valid. exact V.
  - apply half_valid;[apply W|unfold half_base;lia].
Qed.

Theorem install_outside : forall m d a, a < slot d \/ slot d + 64 <= a ->
  install m d a = m a.
Proof.
  intros * B. unfold install, put.
  repeat match goal with
    | |- context [if ?x =? ?y then _ else _] =>
      destruct (Z.eqb_spec x y); [lia|]
  end. reflexivity.
Qed.

Theorem slot_offset : forall p i, node_extent p -> 0 <= i < 64 -> offset p i = p + i.
Proof. unfold node_extent, offset. intros. apply Z.mod_small. lia. Qed.

Local Ltac installed :=
  unfold install, put;
  repeat match goal with
    | |- context [if ?x =? ?y then _ else _] =>
      destruct (Z.eqb_spec x y); [try lia|try lia]
  end.

Theorem install_exact : forall m d, legal_node d -> node_matches (install m d) d.
Proof.
  intros * (E & K & V & L & R & U & H).
  pose proof (half_write (m (slot d)) _ K) as [Key _].
  assert (Hb : 0 <= rank_bits d < half_base) by (unfold half_base;lia).
  pose proof (half_write (m (slot d + 56)) _ Hb) as [Rank _].
  unfold node_matches, read_wide, low, high, node_left, node_right, node_parent.
  repeat rewrite (slot_offset (slot d) _ E) by lia.
  repeat split; installed; try reflexivity; try assumption.
  exact (split_constant _ V).
Qed.

Theorem install_padding : forall m d, legal_node d ->
  high_half (install m d (slot d)) = high_half (m (slot d)) /\
  install m d (slot d + 8) = m (slot d + 8) /\
  high_half (install m d (slot d + 56)) = high_half (m (slot d + 56)).
Proof.
  intros * (E & K & V & L & R & U & H).
  assert (Hb : 0 <= rank_bits d < half_base) by (unfold half_base;lia).
  repeat split; installed; try reflexivity; first [exact (proj2 (half_write _ _ K))|exact (proj2 (half_write _ _ Hb))].
Qed.

Theorem install_separate : forall m d q, node_separate (slot d) q ->
  same_node_words m (install m d) q.
Proof.
  intros * Apart i B D. apply install_outside. unfold node_separate in Apart. lia.
Qed.
