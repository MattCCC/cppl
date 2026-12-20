From Stdlib Require Import List ZArith Bool Lia Sorting.Sorted.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeKernelOrderedTable
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeKernelSysvEncoding
  NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch NativeKernelWalkRowFrame.
Import ListNotations.
Local Open Scope Z_scope.

(* Key and height each occupy the lower four bytes of one word.
   Keep the upper four bytes, including any ABI padding, opaque. *)
Definition half_base := 2 ^ 32.
Definition low_half x := x mod half_base.
Definition high_half x := x / half_base.
Definition replace_half x y := high_half x * half_base + y.

Theorem half_valid : forall x y, word x -> 0 <= y < half_base -> word (replace_half x y).
Proof.
  unfold word, replace_half, high_half, half_base, radix.
  intros * W B. pose proof (Z.mod_pos_bound x (2^32) ltac:(lia)).
  pose proof (Z.div_mod x (2^32) ltac:(lia)). lia.
Qed.

Theorem half_write : forall x y, 0 <= y < half_base ->
  low_half (replace_half x y) = y /\ high_half (replace_half x y) = high_half x.
Proof.
  intros * B. unfold replace_half, low_half.
  assert (P : 0 < half_base) by (unfold half_base;lia).
  rewrite Z.add_comm. split.
  - rewrite Z.mod_add by lia. now apply Z.mod_small.
  - unfold high_half. rewrite Z.div_add by lia. rewrite (Z.div_small _ _ B). lia.
Qed.

Theorem half_idempotent : forall x, replace_half x (low_half x) = x.
Proof.
  intros. unfold replace_half, high_half, low_half.
  rewrite Z.mul_comm. symmetry. apply Z.div_mod. unfold half_base. lia.
Qed.

Definition linear_pair (row : value * value) :=
  exists k v, row = (VInt (KU 32) k, VInt (KI 128) v) /\
    in_kind (KU 32) k = true /\ in_kind (KI 128) v = true.

Definition row_index k := match k with VInt (KU 32) z => z | _ => 0 end.
Definition row_value v := match v with VInt (KI 128) z => z | _ => 0 end.

Theorem pair_projection : forall k v, linear_pair (k,v) ->
  k = VInt (KU 32) (row_index k) /\ v = VInt (KI 128) (row_value v) /\
  0 <= row_index k < half_base /\ in_kind (KI 128) (row_value v) = true.
Proof.
  intros * (a & b & E & K & V). injection E as -> ->.
  change ((0 <=? a) && (a <? half_base) = true) in K.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in K.
  exact (conj eq_refl (conj eq_refl (conj K V))).
Qed.

Record node_spec := NodeSpec {
  slot : Z; index_bits : Z; multiplier : Z; left_link : Z;
  right_link : Z; up_link : Z; rank_bits : Z
}.

Definition legal_node d :=
  node_extent (slot d) /\ 0 <= index_bits d < half_base /\
  in_kind (KI 128) (multiplier d) = true /\
  word (left_link d) /\ word (right_link d) /\ word (up_link d) /\
  0 <= rank_bits d < 2 ^ 31.

Definition node_matches (m : bank) d :=
  let p := slot d in
  low_half (m p) = index_bits d /\
  read_wide m p = multiplier d /\
  node_left m p = left_link d /\ node_right m p = right_link d /\
  node_parent m p = up_link d /\ low_half (m (p+56)) = rank_bits d.

Definition install (m : bank) d : bank :=
  let p := slot d in
  let k := replace_half (m p) (index_bits d) in
  let h := replace_half (m (p+56)) (rank_bits d) in
  put (put (put (put (put (put (put m p k)
    (p+16) (lower_word (multiplier d))) (p+24) (upper_word (multiplier d)))
    (p+32) (left_link d)) (p+40) (right_link d)) (p+48) (up_link d)) (p+56) h.
