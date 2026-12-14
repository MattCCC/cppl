(* Rounding from a bounded summary of the exact value (RFC 0030,
   Implementation 2). The kernel never forms an operation's exact quotient,
   which can need some 2100 bits; it forms a cell: a significand n of at most
   128 bits, an exponent e and a sticky bit s, saying that the exact value,
   counted in half units, lies in [n 2^e, (n+1) 2^e), at its left end exactly
   when s is false. Proven here:

   - round_unbounded_j: rounding depends only on how many half spacings the
     value is (J) and on whether it is exactly that many;
   - round_pos_stable: rounding is constant strictly between two consecutive
     half spacings, so between consecutive midpoints and representable values;
   - round_cell_correct: from a cell fine enough (e = 0, or n of at least prec
     bits), round_cell computes the model's round_pos with bounded integers. *)

From Stdlib Require Import ZArith Lia Bool.
From CppL Require Import FloatRound.
Open Scope Z_scope.

(* Rounding to nearest, ties to even, of J half spacings, exact or not. *)
Definition rne_j (J : Z) (exact : bool) : Z :=
  if Z.even J then J / 2
  else if exact then (if Z.even (J / 2) then J / 2 else J / 2 + 1)
  else J / 2 + 1.

(* 2N / D half units lies in [n 2^e, (n+1) 2^e), at its left end exactly when
   s is false; e may be negative, so both sides are scaled to integers. *)
Definition cell (N D n e : Z) (s : bool) : Prop :=
  n * 2 ^ Z.max e 0 * D <= 2 * N * 2 ^ Z.max (- e) 0 < (n + 1) * 2 ^ Z.max e 0 * D /\
  (s = false <-> n * 2 ^ Z.max e 0 * D = 2 * N * 2 ^ Z.max (- e) 0).

(* The binary logarithm of the integer part, in units, of a value in a cell. *)
Definition log2_cell (n e : Z) : Z := if e =? 0 then Z.log2 (n / 2) else Z.log2 n + e - 1.

(* The rounded magnitude, as a significand and a spacing exponent with the
   significand below 2^prec, or None past the largest finite value. *)
Definition round_cell (f : format) (n e : Z) (s : bool) : option (Z * Z) :=
  let G := Z.max 0 (log2_cell n e - prec f + 1) in
  let Qr := rne_j (n / 2 ^ (G - e)) (negb s && (n mod 2 ^ (G - e) =? 0)) in
  if Qr =? 2 ^ prec f then (if gmax f <? G + 1 then None else Some (2 ^ (prec f - 1), G + 1))
  else if gmax f <? G then None else Some (Qr, G).

Lemma dm a b q r : 0 < b -> 0 <= r < b -> a = q * b + r -> a / b = q /\ a mod b = r.
Proof.
  intros Hb Hr E. split.
  - symmetry. apply (Z.div_unique_pos a b q r); lia.
  - symmetry. apply (Z.mod_unique_pos a b q r); lia.
Qed.

Lemma even_double q : Z.even (2 * q) = true.
Proof. apply Z.even_spec. exists q. reflexivity. Qed.

Lemma even_double_succ q : Z.even (2 * q + 1) = false.
Proof. rewrite Z.even_add, even_double. reflexivity. Qed.

Lemma half_double q : 2 * q / 2 = q.
Proof. rewrite Z.mul_comm. apply Z.div_mul. lia. Qed.

Lemma half_double_succ q : (2 * q + 1) / 2 = q.
Proof. apply (proj1 (dm (2 * q + 1) 2 q 1 ltac:(lia) ltac:(lia) ltac:(lia))). Qed.

Lemma half_J N DL : 0 < DL -> 2 * N / DL / 2 = N / DL.
Proof.
  intros HDL. rewrite Z.div_div by lia. replace (DL * 2) with (2 * DL) by ring.
  apply Z.div_mul_cancel_l; lia.
Qed.

Lemma rne_j_range J ex : J / 2 <= rne_j J ex <= J / 2 + 1.
Proof. unfold rne_j. destruct (Z.even J), ex; try destruct (Z.even (J / 2)); lia. Qed.

Lemma rne_halves N DL :
  0 <= N -> 0 < DL -> rne (N / DL) (N mod DL) DL = rne_j (2 * N / DL) (2 * N mod DL =? 0).
Proof.
  intros HN HDL.
  pose proof (Z.div_mod N DL ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound N DL HDL) as HR.
  set (Q := N / DL) in *. set (R := N mod DL) in *.
  destruct (rne_spec Q R DL) as (Hlt & Hgt & Heq).
  destruct (Z.lt_trichotomy (2 * R) DL) as [C|[C|C]].
  - destruct (dm (2 * N) DL (2 * Q) (2 * R) HDL ltac:(lia) ltac:(lia)) as [HJ Hr].
    rewrite HJ, Hr, (Hlt C). unfold rne_j. rewrite even_double, half_double. reflexivity.
  - destruct (dm (2 * N) DL (2 * Q + 1) 0 HDL ltac:(lia) ltac:(lia)) as [HJ Hr].
    rewrite HJ, Hr, (Heq C). unfold rne_j. rewrite even_double_succ, half_double_succ. reflexivity.
  - destruct (dm (2 * N) DL (2 * Q + 1) (2 * R - DL) HDL ltac:(lia) ltac:(lia)) as [HJ Hr].
    rewrite HJ, Hr, (Hgt C). unfold rne_j. rewrite even_double_succ, half_double_succ.
    replace (2 * R - DL =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

Section Cells.

Variable f : format.

Lemma round_unbounded_j N D :
  0 < N -> 0 < D ->
  round_unbounded f N D =
  rne_j (2 * N / (D * 2 ^ quantum f N D)) (2 * N mod (D * 2 ^ quantum f N D) =? 0) *
  2 ^ quantum f N D.
Proof.
  intros HN HD. pose proof (quantum_nonneg f N D) as HG. pose proof (pow2_pos _ HG).
  unfold round_unbounded. cbv zeta. rewrite rne_halves by nia. reflexivity.
Qed.

(* Rounding is constant strictly between two consecutive half spacings: two
   quotients of one spacing strictly inside the same (J, J + 1) half spacings
   round alike. *)
Theorem round_pos_stable N1 D1 N2 D2 J :
  0 < N1 -> 0 < D1 -> 0 < N2 -> 0 < D2 -> quantum f N1 D1 = quantum f N2 D2 ->
  J * (D1 * 2 ^ quantum f N1 D1) < 2 * N1 < (J + 1) * (D1 * 2 ^ quantum f N1 D1) ->
  J * (D2 * 2 ^ quantum f N2 D2) < 2 * N2 < (J + 1) * (D2 * 2 ^ quantum f N2 D2) ->
  round_pos f N1 D1 = round_pos f N2 D2.
Proof.
  intros HN1 HD1 HN2 HD2 HG H1 H2.
  assert (E : round_unbounded f N1 D1 = round_unbounded f N2 D2).
  { pose proof (quantum_nonneg f N1 D1) as HG1. pose proof (pow2_pos _ HG1) as HL.
    rewrite (round_unbounded_j N1 D1 HN1 HD1), (round_unbounded_j N2 D2 HN2 HD2), <- HG.
    rewrite <- HG in H2.
    set (L := 2 ^ quantum f N1 D1) in *.
    destruct (dm (2 * N1) (D1 * L) J (2 * N1 - J * (D1 * L)) ltac:(nia) ltac:(lia) ltac:(lia))
      as [J1 R1].
    destruct (dm (2 * N2) (D2 * L) J (2 * N2 - J * (D2 * L)) ltac:(nia) ltac:(lia) ltac:(lia))
      as [J2 R2].
    rewrite J1, R1, J2, R2.
    replace (2 * N1 - J * (D1 * L) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (2 * N2 - J * (D2 * L) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    reflexivity. }
  unfold round_pos. rewrite E. reflexivity.
Qed.

Lemma cell_pos N D n e s :
  0 <= e ->
  cell N D n e s <->
  (n * 2 ^ e * D <= 2 * N < (n + 1) * 2 ^ e * D /\ (s = false <-> n * 2 ^ e * D = 2 * N)).
Proof.
  intros He. unfold cell. rewrite (Z.max_l e 0) by lia. rewrite (Z.max_r (- e) 0) by lia.
  rewrite Z.pow_0_r, !Z.mul_1_r. reflexivity.
Qed.

Lemma cell_neg N D n e s :
  e < 0 ->
  cell N D n e s <->
  (n * D <= 2 * N * 2 ^ (- e) < (n + 1) * D /\ (s = false <-> n * D = 2 * N * 2 ^ (- e))).
Proof.
  intros He. unfold cell. rewrite (Z.max_r e 0) by lia. rewrite (Z.max_l (- e) 0) by lia.
  rewrite Z.pow_0_r, !Z.mul_1_r. reflexivity.
Qed.

(* An exact value: n 2^e half units, for any e. *)
Lemma cell_exact N D n e :
  0 < D -> n * 2 ^ Z.max e 0 * D = 2 * N * 2 ^ Z.max (- e) 0 -> cell N D n e false.
Proof.
  intros HD E. pose proof (pow2_pos (Z.max e 0) ltac:(lia)).
  unfold cell. split; [nia | split; [intros _; exact E | reflexivity]].
Qed.

(* A cell below a half unit is shifted to e = 0, folding what is shifted out
   into the sticky bit. *)
Lemma cell_shift N D m k s :
  0 < D -> k < 0 -> 0 <= m -> cell N D m k s ->
  cell N D (m / 2 ^ (- k)) 0 (s || negb (m mod 2 ^ (- k) =? 0)).
Proof.
  intros HD Hk Hm Hc. apply (cell_neg N D m k s Hk) in Hc. apply (cell_pos N D _ 0 _ ltac:(lia)).
  pose proof (pow2_pos (- k) ltac:(lia)) as HB.
  set (B := 2 ^ (- k)) in *.
  pose proof (Z.div_mod m B ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound m B HB) as Hr.
  set (n := m / B) in *. set (r := m mod B) in *.
  destruct Hc as [[Hlo Hhi] Hs].
  rewrite Z.pow_0_r, !Z.mul_1_r.
  assert (Hn0 : 0 <= n) by (apply Z.div_pos; lia).
  assert (HnB : n * B * D <= m * D) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Hm1 : (m + 1) * D <= (n + 1) * B * D) by (apply Z.mul_le_mono_nonneg_r; lia).
  split; [split|].
  - apply (proj2 (Z.mul_le_mono_pos_r (n * D) (2 * N) B HB)). lia.
  - apply (proj2 (Z.mul_lt_mono_pos_r B (2 * N) ((n + 1) * D) HB)). lia.
  - split.
    + intros H. apply orb_false_iff in H as [H0 H1].
      apply negb_false_iff, Z.eqb_eq in H1. apply Hs in H0.
      apply (Z.mul_cancel_r _ _ B ltac:(lia)). rewrite <- H0. rewrite Hdm, H1. ring.
    + intros H. apply orb_false_iff.
      assert (E : 2 * N * B = n * D * B) by (rewrite <- H; ring).
      assert (EmD : m * D = 2 * N * B) by lia.
      split; [apply Hs; lia|].
      apply negb_false_iff, Z.eqb_eq.
      assert (Em : m * D = (B * n) * D) by lia.
      apply (Z.mul_cancel_r _ _ D ltac:(lia)) in Em. lia.
Qed.

(* An exact cell is moved down, its significand widened, to the precision
   the rounding needs. *)
Lemma cell_normalize N D n e t :
  0 < D -> 0 <= t <= e -> cell N D n e false -> cell N D (n * 2 ^ t) (e - t) false.
Proof.
  intros HD Ht Hc. apply (cell_pos N D n e false ltac:(lia)) in Hc.
  apply (cell_pos N D _ (e - t) false ltac:(lia)).
  destruct Hc as [_ Hs]. pose proof (proj1 Hs eq_refl) as E.
  pose proof (pow2_pos t (proj1 Ht)). pose proof (pow2_pos (e - t) ltac:(lia)).
  assert (Hsplit : 2 ^ e = 2 ^ t * 2 ^ (e - t)) by (rewrite <- pow2_add by lia; f_equal; lia).
  rewrite Hsplit in E.
  split; [split|split]; [nia | nia | intros _; nia | intros _; reflexivity].
Qed.

Lemma log2_range X n k :
  1 <= n -> 0 <= k -> n * 2 ^ k <= X < (n + 1) * 2 ^ k -> Z.log2 X = Z.log2 n + k.
Proof.
  intros Hn Hk [Hlo Hhi]. pose proof (Z.log2_spec n ltac:(lia)) as [Hl Hh].
  pose proof (Z.log2_nonneg n). pose proof (pow2_pos k Hk).
  apply Z.log2_unique; [lia|]. split.
  - rewrite pow2_add by lia. nia.
  - replace (Z.succ (Z.log2 n + k)) with (Z.succ (Z.log2 n) + k) by lia.
    rewrite pow2_add by lia. nia.
Qed.

Lemma cell_log2 N D n e s :
  0 < D -> 0 <= e -> (e = 0 \/ 1 <= n) -> cell N D n e s -> Z.log2 (N / D) = log2_cell n e.
Proof.
  intros HD He Hn Hc. apply (cell_pos N D n e s He) in Hc. destruct Hc as [[Hlo Hhi] _].
  unfold log2_cell. destruct (Z.eqb_spec e 0) as [E0|E0].
  - subst e. rewrite Z.pow_0_r, Z.mul_1_r in Hlo, Hhi. f_equal.
    pose proof (Z.div_mod n 2 ltac:(lia)) as Hn2. pose proof (Z.mod_pos_bound n 2 ltac:(lia)).
    apply Z.le_antisymm.
    + apply Z.lt_succ_r, Z.div_lt_upper_bound; [lia|]. nia.
    + apply Z.div_le_lower_bound; [lia|]. nia.
  - assert (Hsplit : 2 ^ e = 2 * 2 ^ (e - 1)) by (rewrite <- pow2_succ by lia; f_equal; lia).
    pose proof (pow2_pos (e - 1) ltac:(lia)) as Hp.
    rewrite Hsplit in Hlo, Hhi.
    replace (Z.log2 n + e - 1) with (Z.log2 n + (e - 1)) by lia.
    apply log2_range; [lia | lia |]. split.
    + apply Z.div_le_lower_bound; [lia|]. nia.
    + apply Z.div_lt_upper_bound; [lia|]. nia.
Qed.

Lemma cell_J N D n e s G :
  0 < D -> 0 <= e <= G -> 0 <= n -> cell N D n e s ->
  2 * N / (D * 2 ^ G) = n / 2 ^ (G - e) /\
  (2 * N mod (D * 2 ^ G) =? 0) = negb s && (n mod 2 ^ (G - e) =? 0).
Proof.
  intros HD HeG Hn Hc. apply (cell_pos N D n e s ltac:(lia)) in Hc. destruct Hc as [[Hlo Hhi] Hs].
  pose proof (pow2_pos (G - e) ltac:(lia)) as HP. pose proof (pow2_pos e ltac:(lia)) as He.
  assert (Hsplit : 2 ^ G = 2 ^ (G - e) * 2 ^ e) by (rewrite <- pow2_add by lia; f_equal; lia).
  set (P := 2 ^ (G - e)) in *. set (E := 2 ^ e) in *.
  pose proof (Z.div_mod n P ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound n P HP) as Hr.
  set (j := n / P) in *. set (r := n mod P) in *.
  assert (Hj0 : 0 <= j) by (apply Z.div_pos; lia).
  assert (Hle : j * P * E * D <= n * E * D) by (apply Z.mul_le_mono_nonneg_r; [lia|]; nia).
  assert (Hlt : (n + 1) * E * D <= (j + 1) * P * E * D) by (apply Z.mul_le_mono_nonneg_r; [lia|]; nia).
  rewrite Hsplit.
  destruct (dm (2 * N) (D * (P * E)) j (2 * N - j * (D * (P * E))) ltac:(nia) ltac:(nia) ltac:(lia))
    as [HJ HR].
  rewrite HJ, HR. split; [reflexivity|].
  destruct (Z.eqb_spec (2 * N - j * (D * (P * E))) 0) as [R0|R0].
  - assert (En : n * E * D = 2 * N) by nia.
    assert (Hjn : j * P * E * D = n * E * D) by nia.
    assert (Hjn' : j * P = n) by (apply (Z.mul_cancel_r _ _ (E * D) ltac:(nia)); nia).
    rewrite (proj2 Hs En). cbn [negb andb]. symmetry. apply Z.eqb_eq. lia.
  - destruct s; [reflexivity|]. cbn [negb andb].
    destruct (Z.eqb_spec r 0) as [Hr0|Hr0]; [|reflexivity].
    exfalso. apply R0. pose proof (proj1 Hs eq_refl) as En.
    assert (Hn' : n = j * P) by lia. rewrite Hn' in En. nia.
Qed.

Theorem round_cell_correct N D n e s :
  0 < N -> 0 < D -> 0 <= e -> 0 <= n -> (e = 0 \/ 2 ^ prec f <= n) -> cell N D n e s ->
  round_pos f N D = option_map (fun p => fst p * 2 ^ snd p) (round_cell f n e s).
Proof.
  intros HN HD He Hn Hfine Hc. pose proof (prec_ge_2 f) as Hp. pose proof (gmax_ge_0 f) as Hg.
  pose proof (pow2_pos (prec f) ltac:(lia)) as HP.
  assert (HL : Z.log2 (N / D) = log2_cell n e)
    by (apply (cell_log2 N D n e s HD He); [lia | exact Hc]).
  assert (Hq : quantum f N D = Z.max 0 (log2_cell n e - prec f + 1))
    by (unfold quantum; rewrite HL; reflexivity).
  set (G := Z.max 0 (log2_cell n e - prec f + 1)) in *.
  assert (HG0 : 0 <= G) by (unfold G; lia).
  assert (HeG : e <= G).
  { destruct Hfine as [->|Hbig]; [lia|].
    assert (prec f <= Z.log2 n) by (apply Z.log2_le_pow2; lia).
    unfold G, log2_cell. destruct (Z.eqb_spec e 0); lia. }
  destruct (cell_J N D n e s G HD (conj He HeG) Hn Hc) as [HJ Hex].
  destruct (decompose f N D HN HD) as (G' & Q & R & HG' & _ & HNdm & HR & HQ & HQG & HqG').
  rewrite Hq in HqG'. subst G'.
  pose proof (pow2_pos G HG0) as HL2.
  assert (HQe : Q = n / 2 ^ (G - e) / 2).
  { rewrite <- HJ, half_J by nia.
    symmetry. apply (proj1 (dm N (D * 2 ^ G) Q R ltac:(nia) HR ltac:(lia))). }
  unfold round_pos. rewrite (round_unbounded_j N D HN HD), Hq, HJ, Hex.
  unfold round_cell. fold G. cbv zeta.
  set (Qr := rne_j (n / 2 ^ (G - e)) (negb s && (n mod 2 ^ (G - e) =? 0))).
  pose proof (rne_j_range (n / 2 ^ (G - e)) (negb s && (n mod 2 ^ (G - e) =? 0))) as HQr.
  fold Qr in HQr. rewrite <- HQe in HQr.
  pose proof (pow2_prec f) as Hpp. pose proof (pow2_pos (prec f - 1) ltac:(lia)) as Hp1.
  pose proof (pow2_pos (gmax f) Hg) as Hgm.
  unfold fmax.
  destruct (Z.eqb_spec Qr (2 ^ prec f)) as [Etop|Etop].
  - rewrite Etop.
    destruct (Z.ltb_spec (gmax f) (G + 1)) as [Ov|Ov].
    + assert (2 ^ gmax f <= 2 ^ G) by (apply pow2_le; lia).
      replace ((2 ^ prec f - 1) * 2 ^ gmax f <? 2 ^ prec f * 2 ^ G) with true
        by (symmetry; apply Z.ltb_lt; nia).
      reflexivity.
    + assert (Hle : 2 ^ (G + 1) <= 2 ^ gmax f) by (apply pow2_le; lia).
      rewrite pow2_succ in Hle by lia.
      replace ((2 ^ prec f - 1) * 2 ^ gmax f <? 2 ^ prec f * 2 ^ G) with false
        by (symmetry; apply Z.ltb_ge; nia).
      cbn [option_map fst snd]. f_equal. rewrite pow2_succ by lia. lia.
  - assert (HQr' : Qr < 2 ^ prec f) by lia.
    destruct (Z.ltb_spec (gmax f) G) as [Ov|Ov].
    + assert (Hpos : 0 < G) by lia. specialize (HQG Hpos).
      assert (Hle : 2 ^ (gmax f + 1) <= 2 ^ G) by (apply pow2_le; lia).
      rewrite pow2_succ in Hle by lia.
      replace ((2 ^ prec f - 1) * 2 ^ gmax f <? Qr * 2 ^ G) with true
        by (symmetry; apply Z.ltb_lt; nia).
      reflexivity.
    + assert (Hle : 2 ^ G <= 2 ^ gmax f) by (apply pow2_le; lia).
      replace ((2 ^ prec f - 1) * 2 ^ gmax f <? Qr * 2 ^ G) with false
        by (symmetry; apply Z.ltb_ge; nia).
      reflexivity.
Qed.

End Cells.
