(* Mathematical invariant of the restoring-division algorithm in
   kernel/src/types.cpp (divide_magnitudes, wide branch).

   The quotient is accumulated in prefix form, whereas C++ sets a bit in
   its final position. This file does not prove that representation bridge,
   the C++ execution semantics, the fast path, or signed reconstruction.
   In particular it must not be used to claim native kernel refinement. *)
From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Definition bit_value (b : bool) : Z := if b then 1 else 0.

Lemma bit_value_bound : forall b, 0 <= bit_value b <= 1.
Proof. intros []; simpl; lia. Qed.

Definition div_invariant (d n : Z) (qr : Z * Z) : Prop :=
  0 <= fst qr /\ 0 <= snd qr < d /\
  n = fst qr * d + snd qr.

Definition restore_step (d : Z) (qr : Z * Z) (b : bool) : Z * Z :=
  let t := 2 * snd qr + bit_value b in
  if d <=? t then (2 * fst qr + 1, t - d)
  else (2 * fst qr, t).

Lemma restore_step_invariant : forall d n qr b,
  div_invariant d n qr ->
  div_invariant d (2 * n + bit_value b) (restore_step d qr b).
Proof.
  intros d n [q r] b H.
  unfold div_invariant in H. cbn [fst snd] in H.
  destruct H as [Hq [[Hr Hrd] Hn]].
  pose proof (bit_value_bound b) as Hb.
  unfold restore_step, div_invariant. cbn [fst snd].
  destruct (d <=? 2 * r + bit_value b) eqn:E; cbn [fst snd].
  - apply Z.leb_le in E. repeat split; nia.
  - apply Z.leb_gt in E. repeat split; nia.
Qed.

(* Consume the input in most-significant-bit first order, with no bound on
   the number of bits. The C++ wide branch consumes exactly 128 bits. *)
Fixpoint read_prefix (n : Z) (bs : list bool) : Z :=
  match bs with
  | [] => n
  | b :: rest => read_prefix (2 * n + bit_value b) rest
  end.

Fixpoint restore_run (d : Z) (qr : Z * Z) (bs : list bool) : Z * Z :=
  match bs with
  | [] => qr
  | b :: rest => restore_run d (restore_step d qr b) rest
  end.

Theorem restore_run_invariant : forall bs d n qr,
  div_invariant d n qr ->
  div_invariant d (read_prefix n bs) (restore_run d qr bs).
Proof.
  induction bs as [|b bs IH]; intros d n qr H; simpl.
  - exact H.
  - apply IH. apply restore_step_invariant. exact H.
Qed.

(* Euclidean quotient and remainder are uniquely characterized by this
   invariant for a positive divisor. *)
Lemma div_pair_unique : forall d n q r q' r',
  0 < d -> 0 <= r < d -> 0 <= r' < d ->
  n = q * d + r -> n = q' * d + r' ->
  (q, r) = (q', r').
Proof.
  intros d n q r q' r' Hd Hr Hr' H H'.
  assert (E : q = q').
  { destruct (Z.lt_trichotomy q q') as [L | [Eq | G]].
    - assert (M : (q + 1) * d <= q' * d).
      { apply Z.mul_le_mono_nonneg_r; lia. }
      nia.
    - exact Eq.
    - assert (M : (q' + 1) * d <= q * d).
      { apply Z.mul_le_mono_nonneg_r; lia. }
      nia. }
  subst q'. assert (R : r = r') by lia. subst r'. reflexivity.
Qed.

Theorem restore_run_correct : forall bs d,
  0 < d ->
  restore_run d (0, 0) bs =
  (read_prefix 0 bs / d, read_prefix 0 bs mod d).
Proof.
  intros bs d Hd.
  assert (H0 : div_invariant d 0 (0, 0)).
  { unfold div_invariant. simpl. lia. }
  pose proof (restore_run_invariant bs d 0 (0, 0) H0) as H.
  destruct (restore_run d (0, 0) bs) as [q r] eqn:E.
  try rewrite E in H.
  unfold div_invariant in H. cbn [fst snd] in H.
  destruct H as [_ [Hr Hn]].
  assert (D : d <> 0) by lia.
  pose proof (Z.div_mod (read_prefix 0 bs) d D) as Hdiv.
  pose proof (Z.mod_pos_bound (read_prefix 0 bs) d Hd) as Hmod.
  apply div_pair_unique with (d := d) (n := read_prefix 0 bs); try assumption; nia.
Qed.

(* An unsigned 128-bit register can hold the shifted remainder in the C++
   loop, if d is a nonzero magnitude of a signed 128-bit input. *)
Theorem restoring_scratch_fits : forall d r b,
  0 < d <= 2 ^ 127 -> 0 <= r < d ->
  0 <= 2 * r + bit_value b < 2 ^ 128.
Proof.
  intros d r b Hd Hr.
  pose proof (bit_value_bound b) as Hb.
  assert (E : 2 ^ 128 = 2 * 2 ^ 127) by reflexivity.
  rewrite E. lia.
Qed.

Example thirteen_over_three :
  restore_run 3 (0, 0) [true; true; false; true] = (4, 1).
Proof. vm_compute. reflexivity. Qed.

Example thirteen_over_twenty :
  restore_run 20 (0, 0) [true; true; false; true] = (0, 13).
Proof. vm_compute. reflexivity. Qed.
