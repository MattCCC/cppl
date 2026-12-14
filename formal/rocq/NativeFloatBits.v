(* Bounded unsigned operations used by floating.cpp's Evaluator. The
   mathematical equivalences below are for the written arithmetic model,
   not a proof of C++ machine execution or of the complete float evaluator. *)
From Stdlib Require Import ZArith Lia Bool.
From CppL Require Import FloatRound FloatCell.
Open Scope Z_scope.

Definition uint128 (n : Z) : Prop := 0 <= n < 2 ^ 128.
Definition native_shifted_down (n k : Z) : Z :=
  if 128 <=? k then 0 else Z.shiftr n k.
Definition native_low_bits (n k : Z) : Z :=
  if 128 <=? k then n else Z.land n (2 ^ k - 1).

Lemma native_shifted_down_correct : forall n k,
  uint128 n -> 0 <= k -> native_shifted_down n k = n / 2 ^ k.
Proof.
  intros n k Hn Hk. unfold native_shifted_down, uint128 in *.
  destruct (128 <=? k) eqn:E.
  - apply Z.leb_le in E.
    assert (2 ^ 128 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia).
    symmetry. apply Z.div_small. lia.
  - apply Z.shiftr_div_pow2. exact Hk.
Qed.

Lemma native_low_bits_correct : forall n k,
  uint128 n -> 0 <= k -> native_low_bits n k = n mod 2 ^ k.
Proof.
  intros n k Hn Hk. unfold native_low_bits, uint128 in *.
  destruct (128 <=? k) eqn:E.
  - apply Z.leb_le in E.
    assert (2 ^ 128 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia).
    symmetry. apply Z.mod_small. lia.
  - replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; lia).
    apply Z.land_ones. exact Hk.
Qed.

(* C++ uses two shifts and tests the low bit, including the half-spacing
   tie-to-even test. All are exact when the unsigned operand is admitted. *)
Definition native_rne_j (J : Z) (exact : bool) : Z :=
  let half := native_shifted_down J 1 in
  if native_low_bits J 1 =? 0 then half
  else if exact then (if native_low_bits half 1 =? 0 then half else half + 1)
  else half + 1.

Lemma half_fits : forall J, uint128 J -> uint128 (J / 2).
Proof.
  intros J H. unfold uint128 in *.
  pose proof (Z.div_mod J 2 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound J 2 ltac:(lia)) as B.
  lia.
Qed.

Lemma native_rne_j_correct : forall J exact,
  uint128 J -> native_rne_j J exact = rne_j J exact.
Proof.
  intros J exact H. unfold native_rne_j, rne_j.
  rewrite native_shifted_down_correct by (exact H || lia).
  rewrite (native_low_bits_correct J 1 H ltac:(lia)).
  change (2 ^ 1) with 2.
  rewrite (native_low_bits_correct (J / 2) 1 (half_fits J H) ltac:(lia)).
  change (2 ^ 1) with 2.
  assert (even_mod : forall n, Z.even n = (n mod 2 =? 0)).
  { intro n. apply eq_true_iff_eq. rewrite Zeven_mod, <- Zeq_is_eq_bool, Z.eqb_eq. reflexivity. }
  now rewrite !even_mod.
Qed.

Lemma native_rne_j_fits : forall J exact,
  uint128 J -> uint128 (native_rne_j J exact).
Proof.
  intros J exact H. rewrite native_rne_j_correct by exact H.
  pose proof (rne_j_range J exact) as R.
  unfold uint128 in *. pose proof (Z.div_mod J 2 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound J 2 ltac:(lia)) as B.
  lia.
Qed.

(* The caller's bit-width/logarithm contract is explicit. None on the outer
   option is refusal (invalid shift), whereas Some None is a legitimate
   floating overflow. The native log2's high/low implementation is not
   verified here. *)
Definition bounded_round_cell (f : format) (n e : Z) (s : bool)
    : option (option (Z * Z)) :=
  let G := Z.max 0 (log2_cell n e - prec f + 1) in
  let k := G - e in
  if (0 <=? k) && (k <? 128) then
    let Qr := native_rne_j (native_shifted_down n k)
      (negb s && (native_low_bits n k =? 0)) in
    Some (if Qr =? 2 ^ prec f then
      (if gmax f <? G + 1 then None else Some (2 ^ (prec f - 1), G + 1))
      else if gmax f <? G then None else Some (Qr,G))
  else None.

Lemma shifted_uint128 : forall n k,
  uint128 n -> 0 <= k -> uint128 (n / 2 ^ k).
Proof.
  intros n k Hn Hk. unfold uint128 in *.
  assert (HP : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.div_mod n (2^k) ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound n (2^k) HP) as R.
  assert (0 <= n / 2 ^ k) by (apply Z.div_pos; lia).
  nia.
Qed.

Theorem bounded_round_cell_refines : forall f n e s r,
  uint128 n -> bounded_round_cell f n e s = Some r -> r = round_cell f n e s.
Proof.
  intros f n e s r H E. unfold bounded_round_cell in E. unfold round_cell.
  set (G := Z.max 0 (log2_cell n e - prec f + 1)) in *.
  set (k := G-e) in *.
  destruct ((0 <=? k) && (k <? 128)) eqn:B; [|discriminate].
  apply andb_true_iff in B as [L U]. apply Z.leb_le in L.
  rewrite (native_shifted_down_correct n k H L) in E.
  rewrite (native_low_bits_correct n k H L) in E.
  rewrite native_rne_j_correct in E by (apply shifted_uint128; assumption).
  inversion E. reflexivity.
Qed.

Example rne_half_tie_even : native_rne_j 5 true = 2.
Proof. vm_compute. reflexivity. Qed.
Example rne_half_tie_odd : native_rne_j 7 true = 4.
Proof. vm_compute. reflexivity. Qed.
Example rne_half_with_sticky_bit : native_rne_j 5 false = 3.
Proof. vm_compute. reflexivity. Qed.
