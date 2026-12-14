(* The kernel's evaluation of a concrete operation on finite nonzero operands
   (RFC 0030, Implementation 2), with integers of at most 128 bits: each
   operation builds a cell of its exact result (FloatCell.v) without forming
   the result, round_cell rounds it, and finish writes the encoding
   (FloatEncode.v). Each is proven to give the encoding of the model's value
   (FloatOps.v). An operand is a sign, a significand m and a spacing exponent
   q, read off the literal's fields: m = T, q = 0 for E = 0, and m = hp + T,
   q = E - 1 otherwise. *)

From Stdlib Require Import ZArith Lia Bool.
From CppL Require Import FloatRound FloatOps FloatEncode FloatCell.
Open Scope Z_scope.

Definition signed (s : bool) (a : Z) : Z := if s then - a else a.

Definition operand (f : format) (m q : Z) : Prop :=
  0 < m < 2 ^ prec f /\ 0 <= q <= gmax f /\ (0 < q -> 2 ^ (prec f - 1) <= m).

(* An exact cell made fine: its significand widened to prec bits, or its
   exponent brought to 0. *)
Definition norm (f : format) (n e : Z) : Z * Z :=
  if (e =? 0) || (2 ^ prec f <=? n) then (n, e)
  else (n * 2 ^ Z.min e (prec f - Z.log2 n), e - Z.min e (prec f - Z.log2 n)).

(* The cell of exactly m 2^k half units. *)
Definition exact_cell (f : format) (m k : Z) : Z * Z * bool :=
  if k <? 0 then (m / 2 ^ (- k), 0, negb (m mod 2 ^ (- k) =? 0))
  else (fst (norm f m k), snd (norm f m k), false).

(* A cell, brought to exponent 0 if below it. *)
Definition sticky_cell (n k : Z) (s : bool) : Z * Z * bool :=
  if k <? 0 then (n / 2 ^ (- k), 0, s || negb (n mod 2 ^ (- k) =? 0)) else (n, k, s).

(* The encoding of a nonzero exact value of sign rs rounded from its cell. *)
Definition finish (f : format) (rs : bool) (c : Z * Z * bool) : Z :=
  match round_cell f (fst (fst c)) (snd (fst c)) (snd c) with
  | None => sbit f rs + top f * hp f
  | Some (m, g) => if m =? 0 then sbit f rs else sbit f rs + (g * hp f + m)
  end.

(* Addition, the operand a of the larger spacing exponent first. Within
   prec + 2 exponents the sum is formed exactly; beyond, b lies below an
   eighth of a's spacing and is kept as the sticky bit. z is the sign of an
   exactly zero sum. *)
Definition kadd_ord (f : format) (z sa : bool) (ma qa : Z) (sb : bool) (mb qb : Z) : Z :=
  if qa - qb <=? prec f + 2 then
    let X := signed sa ma * 2 ^ (qa - qb) + signed sb mb in
    if X =? 0 then sbit f z else finish f (X <? 0) (exact_cell f (Z.abs X) (qb + 1))
  else finish f sa (8 * ma - (if Bool.eqb sa sb then 0 else 1), qa - 2, true).

Definition kadd_fin (f : format) (sx : bool) (mx qx : Z) (sy : bool) (my qy : Z) : Z :=
  if qx <? qy then kadd_ord f (sx && sy) sy my qy sx mx qx
  else kadd_ord f (sx && sy) sx mx qx sy my qy.

Definition kmul_fin (f : format) (sx : bool) (mx qx : Z) (sy : bool) (my qy : Z) : Z :=
  finish f (xorb sx sy) (exact_cell f (mx * my) (qx + qy + 1 + emin f)).

(* Division: the significands' quotient to prec + 1 bits and more, its
   remainder the sticky bit. *)
Definition kdiv_fin (f : format) (sx : bool) (mx qx : Z) (sy : bool) (my qy : Z) : Z :=
  let K := prec f + 1 + Z.log2 my - Z.log2 mx in
  finish f (xorb sx sy)
    (sticky_cell (mx * 2 ^ K / my) (qx - emin f + 1 - qy - K) (negb (mx * 2 ^ K mod my =? 0))).

Definition kof_int (f : format) (n : Z) : Z :=
  if n =? 0 then sbit f false else finish f (n <? 0) (exact_cell f (Z.abs n) (1 - emin f)).

Definition kconvert_fin (g f : format) (s : bool) (m q : Z) : Z :=
  finish f s (exact_cell f m (q + 1 + emin g - emin f)).

Lemma sign_w s m q : 0 < m -> 0 <= q -> (signed s m * 2 ^ q <? 0) = s.
Proof.
  intros Hm Hq. pose proof (pow2_pos q Hq).
  destruct s; cbn [signed]; [apply Z.ltb_lt | apply Z.ltb_ge]; nia.
Qed.

Lemma abs_w s m q : 0 <= m -> 0 <= q -> Z.abs (signed s m * 2 ^ q) = m * 2 ^ q.
Proof. intros Hm Hq. pose proof (pow2_pos q Hq). destruct s; cbn [signed]; nia. Qed.

Lemma exact_eq P a u k D :
  0 <= a -> 0 <= u -> k = a + 1 - u -> D = 2 ^ u ->
  P * 2 ^ Z.max k 0 * D = 2 * (P * 2 ^ a) * 2 ^ Z.max (- k) 0.
Proof.
  intros Ha Hu Hk ->. destruct (Z.leb_spec 0 k) as [Hk0|Hk0].
  - rewrite (Z.max_l k 0), (Z.max_r (- k) 0) by lia. rewrite Z.pow_0_r.
    rewrite <- Z.mul_assoc, <- pow2_add by lia. replace (k + u) with (a + 1) by lia.
    rewrite pow2_succ by lia. ring.
  - rewrite (Z.max_r k 0), (Z.max_l (- k) 0) by lia. rewrite Z.pow_0_r.
    replace u with (a + 1 + - k) by lia. rewrite pow2_add, pow2_succ by lia. ring.
Qed.

Section Kernel.

Variable f : format.

Lemma round_cell_shape N D n e s m g :
  0 < N -> 0 < D -> 0 <= e -> 0 <= n -> (e = 0 \/ 2 ^ prec f <= n) -> cell N D n e s ->
  round_cell f n e s = Some (m, g) ->
  0 <= g /\ 0 <= m < 2 ^ prec f /\ (0 < g -> 2 ^ (prec f - 1) <= m).
Proof.
  intros HN HD He Hn Hfine Hc Hr. pose proof (prec_ge_2 f) as Hp. pose proof (gmax_ge_0 f) as Hg.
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
  destruct (cell_J N D n e s G HD (conj He HeG) Hn Hc) as [HJ _].
  destruct (decompose f N D HN HD) as (G' & Q & R & HG' & _ & HNdm & HR & HQ & HQG & HqG').
  rewrite Hq in HqG'. subst G'.
  pose proof (pow2_pos G HG0) as HL2.
  assert (HQe : Q = n / 2 ^ (G - e) / 2).
  { rewrite <- HJ, half_J by nia.
    symmetry. apply (proj1 (dm N (D * 2 ^ G) Q R ltac:(nia) HR ltac:(lia))). }
  unfold round_cell in Hr. fold G in Hr. cbv zeta in Hr.
  set (Qr := rne_j (n / 2 ^ (G - e)) (negb s && (n mod 2 ^ (G - e) =? 0))) in *.
  pose proof (rne_j_range (n / 2 ^ (G - e)) (negb s && (n mod 2 ^ (G - e) =? 0))) as HQr.
  fold Qr in HQr. rewrite <- HQe in HQr.
  pose proof (pow2_prec f) as Hpp. pose proof (pow2_pos (prec f - 1) ltac:(lia)).
  destruct (Z.eqb_spec Qr (2 ^ prec f)) as [Etop|Etop].
  - destruct (gmax f <? G + 1); [discriminate|]. injection Hr as <- <-. lia.
  - destruct (gmax f <? G); [discriminate|]. injection Hr as <- <-.
    split; [lia|]. split; [lia|]. intros Hpos. specialize (HQG Hpos). lia.
Qed.

Lemma finish_correct z N D n e s :
  N <> 0 -> 0 < D -> 0 <= e -> 0 <= n -> (e = 0 \/ 2 ^ prec f <= n) -> cell (Z.abs N) D n e s ->
  finish f (N <? 0) (n, e, s) = encode f (round f z N D).
Proof.
  intros HN HD He Hn Hfine Hc.
  assert (HaN : 0 < Z.abs N) by lia.
  unfold finish, round. cbn [fst snd].
  replace (N =? 0) with false by (symmetry; apply Z.eqb_neq; exact HN).
  rewrite (round_cell_correct f (Z.abs N) D n e s HaN HD He Hn Hfine Hc).
  destruct (round_cell f n e s) as [[m g]|] eqn:Hr; cbn [option_map fst snd].
  - destruct (round_cell_shape (Z.abs N) D n e s m g HaN HD He Hn Hfine Hc Hr) as (Hg & Hm & Hmg).
    pose proof (pow2_pos g Hg) as Hpg.
    destruct (Z.eqb_spec m 0) as [M0|M0].
    + subst m. rewrite Z.mul_0_l. reflexivity.
    + assert (Hscaled : 0 < m * 2 ^ g) by (apply Z.mul_pos_pos; lia).
      replace (m * 2 ^ g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      destruct (sig_mul f m g Hg Hm Hmg) as [Hce Hsi].
      cbn [encode]. destruct (Z.ltb_spec N 0) as [Neg|Pos].
      * rewrite (cexp_opp f), (sig_opp f), Hce, Hsi.
        replace (- (m * 2 ^ g) <? 0) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
      * rewrite Hce, Hsi.
        replace (m * 2 ^ g <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
  - reflexivity.
Qed.

Lemma finish_triple z rs N D c :
  rs = (N <? 0) -> N <> 0 -> 0 < D ->
  cell (Z.abs N) D (fst (fst c)) (snd (fst c)) (snd c) -> 0 <= snd (fst c) -> 0 <= fst (fst c) ->
  (snd (fst c) = 0 \/ 2 ^ prec f <= fst (fst c)) ->
  finish f rs c = encode f (round f z N D).
Proof.
  intros -> HN HD Hc He Hn Hfine. destruct c as [[n e] s]. cbn [fst snd] in *.
  apply finish_correct; assumption.
Qed.

Lemma exact_cell_correct N D m k :
  0 < D -> 0 < m -> m * 2 ^ Z.max k 0 * D = 2 * N * 2 ^ Z.max (- k) 0 ->
  cell N D (fst (fst (exact_cell f m k))) (snd (fst (exact_cell f m k))) (snd (exact_cell f m k)) /\
  0 <= snd (fst (exact_cell f m k)) /\ 0 <= fst (fst (exact_cell f m k)) /\
  (snd (fst (exact_cell f m k)) = 0 \/ 2 ^ prec f <= fst (fst (exact_cell f m k))).
Proof.
  intros HD Hm E. pose proof (cell_exact N D m k HD E) as Hc. pose proof (prec_ge_2 f).
  unfold exact_cell. destruct (Z.ltb_spec k 0) as [Hk|Hk]; cbn [fst snd].
  - split; [exact (cell_shift N D m k false HD Hk ltac:(lia) Hc)|].
    split; [lia|]. split; [apply Z.div_pos; [lia | apply pow2_pos; lia]|]. left; reflexivity.
  - unfold norm. destruct ((k =? 0) || (2 ^ prec f <=? m)) eqn:Hb; cbn [fst snd].
    + apply orb_true_iff in Hb. split; [exact Hc|]. split; [lia|]. split; [lia|].
      destruct Hb as [Hb|Hb]; [left; apply Z.eqb_eq; exact Hb | right; apply Z.leb_le; exact Hb].
    + apply orb_false_iff in Hb as [Hk0 Hsmall]. apply Z.eqb_neq in Hk0. apply Z.leb_gt in Hsmall.
      assert (Hl : Z.log2 m < prec f) by (apply (proj1 (Z.log2_lt_pow2 m (prec f) Hm)); exact Hsmall).
      pose proof (Z.log2_nonneg m) as Hl0.
      assert (Ht : 0 <= Z.min k (prec f - Z.log2 m) <= k) by lia.
      split; [exact (cell_normalize N D m k _ HD Ht Hc)|].
      pose proof (pow2_pos _ (proj1 Ht)).
      split; [lia|]. split; [nia|].
      destruct (Z.min_spec k (prec f - Z.log2 m)) as [[_ M]|[_ M]]; rewrite M; [left; lia | right].
      assert (Hs : 2 ^ prec f = 2 ^ Z.log2 m * 2 ^ (prec f - Z.log2 m))
        by (rewrite <- pow2_add by lia; f_equal; lia).
      pose proof (Z.log2_spec m Hm) as [Hlo _].
      pose proof (pow2_pos (prec f - Z.log2 m) ltac:(lia)). nia.
Qed.

Lemma sticky_cell_correct N D n k s :
  0 < D -> 0 <= n -> (k < 0 \/ 2 ^ prec f <= n) -> cell N D n k s ->
  cell N D (fst (fst (sticky_cell n k s))) (snd (fst (sticky_cell n k s))) (snd (sticky_cell n k s)) /\
  0 <= snd (fst (sticky_cell n k s)) /\ 0 <= fst (fst (sticky_cell n k s)) /\
  (snd (fst (sticky_cell n k s)) = 0 \/ 2 ^ prec f <= fst (fst (sticky_cell n k s))).
Proof.
  intros HD Hn Hfine Hc. unfold sticky_cell. destruct (Z.ltb_spec k 0) as [Hk|Hk]; cbn [fst snd].
  - split; [exact (cell_shift N D n k s HD Hk Hn Hc)|].
    split; [lia|]. split; [apply Z.div_pos; [lia | apply pow2_pos; lia]|]. left; reflexivity.
  - split; [exact Hc|]. split; [lia|]. split; [lia|]. right; lia.
Qed.

Theorem kadd_ord_correct z sa ma qa sb mb qb :
  operand f ma qa -> operand f mb qb -> qb <= qa ->
  kadd_ord f z sa ma qa sb mb qb =
  encode f (round f z (signed sa ma * 2 ^ qa + signed sb mb * 2 ^ qb) 1).
Proof.
  intros (Hma & Hqa & Hna) (Hmb & Hqb & Hnb) Hq. pose proof (prec_ge_2 f) as Hp.
  pose proof (pow2_pos qb ltac:(lia)) as HB. pose proof (pow2_pos (qa - qb) ltac:(lia)) as Hd.
  assert (Hsplit : 2 ^ qa = 2 ^ (qa - qb) * 2 ^ qb) by (rewrite <- pow2_add by lia; f_equal; lia).
  unfold kadd_ord. destruct (Z.leb_spec (qa - qb) (prec f + 2)) as [Near|Far].
  - cbv zeta. set (X := signed sa ma * 2 ^ (qa - qb) + signed sb mb).
    assert (HN : signed sa ma * 2 ^ qa + signed sb mb * 2 ^ qb = X * 2 ^ qb)
      by (unfold X; rewrite Hsplit; ring).
    rewrite HN. destruct (Z.eqb_spec X 0) as [X0|X0].
    + rewrite X0. unfold round. rewrite Z.mul_0_l. reflexivity.
    + assert (E : Z.abs X * 2 ^ Z.max (qb + 1) 0 * 1 =
                  2 * Z.abs (X * 2 ^ qb) * 2 ^ Z.max (- (qb + 1)) 0).
      { rewrite (Z.max_l (qb + 1) 0), (Z.max_r (- (qb + 1)) 0) by lia.
        rewrite Z.pow_0_r, Z.abs_mul, (Z.abs_eq (2 ^ qb)) by lia. rewrite pow2_succ by lia. ring. }
      destruct (exact_cell_correct (Z.abs (X * 2 ^ qb)) 1 (Z.abs X) (qb + 1) ltac:(lia) ltac:(lia) E)
        as (Hc & He & Hn & Hfine).
      apply finish_triple; [| nia | lia | exact Hc | exact He | exact Hn | exact Hfine].
      destruct (Z.ltb_spec X 0), (Z.ltb_spec (X * 2 ^ qb) 0); first [reflexivity | nia].
  - assert (Hqa0 : 0 < qa) by lia. specialize (Hna Hqa0).
    pose proof (pow2_pos (qa - 2) ltac:(lia)) as HA.
    assert (HqA : 2 ^ qa = 4 * 2 ^ (qa - 2))
      by (replace qa with (2 + (qa - 2)) at 1 by lia; rewrite pow2_add by lia; reflexivity).
    assert (Hfar : 2 ^ (qb + prec f + 3) <= 2 ^ qa) by (apply pow2_le; lia).
    rewrite pow2_add, pow2_add in Hfar by lia. change (2 ^ 3) with 8 in Hfar.
    pose proof (pow2_pos (prec f) ltac:(lia)) as HP.
    pose proof (pow2_prec f) as HPP. pose proof (pow2_prec_ge_2 f) as HP2.
    rewrite HqA in Hfar |- *.
    set (A := 2 ^ (qa - 2)) in *. set (B := 2 ^ qb) in *.
    assert (HbB : 2 * (mb * B) < A) by nia.
    assert (HaA : A <= ma * A) by nia.
    assert (HmbB : 0 < mb * B) by nia.
    assert (Hexp : 0 <= qa - 2) by lia.
    apply finish_triple; cbn [fst snd]; [| | lia | | lia | | right; destruct (Bool.eqb sa sb); nia].
    + destruct sa, sb; cbn [signed]; symmetry; first [apply Z.ltb_lt | apply Z.ltb_ge]; nia.
    + destruct sa, sb; cbn [signed]; nia.
    + apply (cell_pos _ _ _ _ _ Hexp). fold A.
      destruct sa, sb; cbn [signed Bool.eqb];
        (split; [split | split; [intros H; discriminate H | intros H; exfalso]]); lia.
    + destruct (Bool.eqb sa sb); nia.
Qed.

Theorem kadd_fin_correct sx mx qx sy my qy :
  operand f mx qx -> operand f my qy ->
  kadd_fin f sx mx qx sy my qy =
  encode f (fadd f (FFin (signed sx mx * 2 ^ qx)) (FFin (signed sy my * 2 ^ qy))).
Proof.
  intros Hx Hy. pose proof Hx as (Hmx & Hqx & _). pose proof Hy as (Hmy & Hqy & _).
  unfold fadd, eval, kadd_fin. cbn [add_outcome signbit units].
  rewrite (sign_w sx mx qx), (sign_w sy my qy) by lia.
  destruct (Z.ltb_spec qx qy) as [Hlt|Hge].
  - rewrite (kadd_ord_correct _ sy my qy sx mx qx Hy Hx ltac:(lia)), Z.add_comm. reflexivity.
  - apply kadd_ord_correct; [exact Hx | exact Hy | lia].
Qed.

Theorem kmul_fin_correct sx mx qx sy my qy :
  operand f mx qx -> operand f my qy ->
  kmul_fin f sx mx qx sy my qy =
  encode f (fmul f (FFin (signed sx mx * 2 ^ qx)) (FFin (signed sy my * 2 ^ qy))).
Proof.
  intros (Hmx & Hqx & _) (Hmy & Hqy & _). pose proof (emin_le_0 f) as He0.
  pose proof (pow2_pos qx ltac:(lia)). pose proof (pow2_pos qy ltac:(lia)).
  unfold fmul, eval, kmul_fin. cbn [mul_outcome signbit units].
  rewrite (sign_w sx mx qx), (sign_w sy my qy) by lia.
  set (N := signed sx mx * 2 ^ qx * (signed sy my * 2 ^ qy)).
  assert (HaN : Z.abs N = mx * my * 2 ^ (qx + qy)).
  { unfold N. rewrite Z.abs_mul, (abs_w sx mx qx), (abs_w sy my qy) by lia.
    rewrite pow2_add by lia. ring. }
  pose proof (pow2_pos (qx + qy) ltac:(lia)).
  assert (E : mx * my * 2 ^ Z.max (qx + qy + 1 + emin f) 0 * 2 ^ (- emin f) =
              2 * Z.abs N * 2 ^ Z.max (- (qx + qy + 1 + emin f)) 0).
  { rewrite HaN. apply (exact_eq _ (qx + qy) (- emin f)); lia. }
  destruct (exact_cell_correct (Z.abs N) (2 ^ (- emin f)) (mx * my) (qx + qy + 1 + emin f)
              ltac:(apply pow2_pos; lia) ltac:(nia) E) as (Hc & He & Hn & Hfine).
  apply finish_triple; [| nia | apply pow2_pos; lia | exact Hc | exact He | exact Hn | exact Hfine].
  unfold N. destruct sx, sy; cbn [signed xorb]; symmetry; first [apply Z.ltb_lt | apply Z.ltb_ge]; nia.
Qed.

(* Keep nonlinear arithmetic out of the division proof's large context of
   powers, rounding parameters, and local definitions. This lemma is proved
   once using the Euclidean remainder bounds and monotonic scaling. *)
Local Lemma scaled_euclidean_cell A d q r W :
  0 < W -> 0 <= r < d -> A = d * q + r ->
  q*d*W <= A*W < (q+1)*d*W /\
  (negb (r =? 0) = false <-> q*d*W = A*W).
Proof.
  intros HW Hr H. rewrite (Z.mul_comm d q) in H.
  assert (HL : q*d <= A) by lia.
  assert (HU : A < (q+1)*d) by (rewrite Z.mul_add_distr_r, Z.mul_1_l; lia).
  split.
  - split.
    + apply Z.mul_le_mono_nonneg_r; lia.
    + clear - HU HW. nia.
  - rewrite negb_false_iff, Z.eqb_eq. split; intro E.
    + rewrite H, E, Z.add_0_r. reflexivity.
    + assert (Q : q*d = A) by (apply (Z.mul_cancel_r _ _ W ltac:(lia)); exact E).
      lia.
Qed.

Theorem kdiv_fin_correct sx mx qx sy my qy :
  operand f mx qx -> operand f my qy ->
  kdiv_fin f sx mx qx sy my qy =
  encode f (fdiv f (FFin (signed sx mx * 2 ^ qx)) (FFin (signed sy my * 2 ^ qy))).
Proof.
  intros (Hmx & Hqx & _) (Hmy & Hqy & _). pose proof (emin_le_0 f) as He0. pose proof (prec_ge_2 f) as Hp.
  pose proof (pow2_pos qx ltac:(lia)) as Hqx2. pose proof (pow2_pos qy ltac:(lia)) as Hqy2.
  pose proof (pow2_pos (- emin f) ltac:(lia)) as Hu2.
  unfold fdiv, eval, kdiv_fin. cbn [div_outcome signbit units].
  rewrite (sign_w sx mx qx), (sign_w sy my qy) by lia.
  cbv zeta.
  assert (Hlx : Z.log2 mx < prec f) by (apply (proj1 (Z.log2_lt_pow2 mx (prec f) ltac:(lia))); lia).
  pose proof (Z.log2_nonneg my) as Hly. pose proof (Z.log2_nonneg mx) as Hlx0.
  set (K := prec f + 1 + Z.log2 my - Z.log2 mx).
  assert (HK : 0 <= K) by (unfold K; lia).
  pose proof (pow2_pos K HK) as HK2.
  set (A := mx * 2 ^ K). set (k := qx - emin f + 1 - qy - K).
  set (N := signed sx mx * 2 ^ qx * 2 ^ (- emin f) * Z.sgn (signed sy my * 2 ^ qy)).
  set (D := Z.abs (signed sy my * 2 ^ qy)).
  assert (HD : D = my * 2 ^ qy) by (unfold D; apply abs_w; lia).
  assert (HsgY : Z.sgn (signed sy my * 2 ^ qy) = if sy then -1 else 1)
    by (destruct sy; cbn [signed]; [apply Z.sgn_neg | apply Z.sgn_pos]; nia).
  assert (HD0 : 0 < D) by (rewrite HD; apply Z.mul_pos_pos; lia).
  assert (HP : 0 < mx * 2 ^ qx * 2 ^ (- emin f)) by (apply Z.mul_pos_pos; [apply Z.mul_pos_pos|]; lia).
  assert (HN : N = (if xorb sx sy then -1 else 1) * (mx * 2 ^ qx * 2 ^ (- emin f)))
    by (unfold N; rewrite HsgY; destruct sx, sy; cbn [signed xorb]; ring).
  clearbody N. set (P := mx * 2 ^ qx * 2 ^ (- emin f)) in *.
  assert (HaN : Z.abs N = P) by (rewrite HN; destruct (xorb sx sy); lia).
  pose proof (Z.div_mod A my ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound A my ltac:(lia)) as Hr.
  set (n0 := A / my) in *. set (r := A mod my) in *.
  (* Both sides of the cell, over W = 2^qy 2^max(k,0). *)
  pose proof (pow2_pos (Z.max k 0) ltac:(lia)) as Hk1. pose proof (pow2_pos (Z.max (- k) 0) ltac:(lia)) as Hk2.
  assert (Hid : 2 * Z.abs N * 2 ^ Z.max (- k) 0 = A * (2 ^ qy * 2 ^ Z.max k 0)).
  { rewrite HaN. unfold A, P.
    replace (2 * (mx * 2 ^ qx * 2 ^ (- emin f)) * 2 ^ Z.max (- k) 0)
      with (mx * (2 * (2 ^ qx * 2 ^ (- emin f) * 2 ^ Z.max (- k) 0))) by ring.
    replace (mx * 2 ^ K * (2 ^ qy * 2 ^ Z.max k 0)) with (mx * (2 ^ K * 2 ^ qy * 2 ^ Z.max k 0)) by ring.
    f_equal. rewrite <- !pow2_add by lia. rewrite <- pow2_succ by lia. f_equal. unfold k. lia. }
  set (W := 2 ^ qy * 2 ^ Z.max k 0) in *.
  assert (HW : 0 < W) by (unfold W; apply Z.mul_pos_pos; lia).
  assert (Hcell : cell (Z.abs N) D n0 k (negb (r =? 0))).
  { unfold cell. rewrite Hid, HD.
    replace (n0 * 2 ^ Z.max k 0 * (my * 2 ^ qy)) with (n0 * my * W) by (unfold W; ring).
    replace ((n0 + 1) * 2 ^ Z.max k 0 * (my * 2 ^ qy)) with ((n0 + 1) * my * W) by (unfold W; ring).
    exact (scaled_euclidean_cell A my n0 r W HW Hr Hdm). }
  assert (Hbig : 2 ^ prec f <= n0).
  { pose proof (Z.log2_spec mx ltac:(lia)) as [Hmx1 _]. pose proof (Z.log2_spec my ltac:(lia)) as [_ Hmy1].
    assert (HA : 2 ^ prec f * 2 ^ Z.succ (Z.log2 my) <= A).
    { unfold A. rewrite <- pow2_add by lia.
      replace (prec f + Z.succ (Z.log2 my)) with (Z.log2 mx + K) by (unfold K; lia).
      rewrite pow2_add by lia. apply Z.mul_le_mono_nonneg_r; lia. }
    apply Z.div_le_lower_bound; [lia|].
    pose proof (pow2_pos (prec f) ltac:(lia)) as Hprec.
    (* The lower bound on the quotient needs only monotonic multiplication. *)
    assert (HB : 2 ^ prec f * my <= 2 ^ prec f * 2 ^ Z.succ (Z.log2 my))
      by (apply Z.mul_le_mono_nonneg_l; lia).
    replace (my * 2 ^ prec f) with (2 ^ prec f * my) by ring. lia. }
  assert (Hn0 : 0 <= n0) by lia.
  destruct (sticky_cell_correct (Z.abs N) D n0 k (negb (r =? 0)) HD0 Hn0 (or_intror Hbig) Hcell)
    as (Hc & He & Hn & Hfine).
  apply finish_triple; [| | exact HD0 | exact Hc | exact He | exact Hn | exact Hfine].
  - rewrite HN. destruct (xorb sx sy); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
  - lia.
Qed.

Theorem kof_int_correct n : kof_int f n = encode f (of_int f n).
Proof.
  pose proof (emin_le_0 f) as He0. pose proof (pow2_pos (- emin f) ltac:(lia)) as Hu.
  unfold kof_int, of_int, of_int_outcome, eval.
  destruct (Z.eqb_spec n 0) as [->|Hn]; [reflexivity|].
  assert (E : Z.abs n * 2 ^ Z.max (1 - emin f) 0 * 1 =
              2 * Z.abs (n * 2 ^ (- emin f)) * 2 ^ Z.max (- (1 - emin f)) 0).
  { rewrite Z.abs_mul, (Z.abs_eq (2 ^ (- emin f))) by lia.
    apply (exact_eq _ (- emin f) 0); [lia | lia | lia | reflexivity]. }
  destruct (exact_cell_correct (Z.abs (n * 2 ^ (- emin f))) 1 (Z.abs n) (1 - emin f)
              ltac:(lia) ltac:(lia) E) as (Hc & He & Hn' & Hfine).
  apply finish_triple; [| nia | lia | exact Hc | exact He | exact Hn' | exact Hfine].
  destruct (Z.ltb_spec n 0), (Z.ltb_spec (n * 2 ^ (- emin f)) 0); first [reflexivity | nia].
Qed.

Theorem kconvert_fin_correct g s m q :
  operand g m q -> kconvert_fin g f s m q = encode f (fconvert g f (FFin (signed s m * 2 ^ q))).
Proof.
  intros (Hm & Hq & _). pose proof (pow2_pos q ltac:(lia)) as Hq2.
  unfold kconvert_fin, fconvert, eval, convert_outcome.
  destruct (Z.leb_spec (emin f) (emin g)) as [Hle|Hgt].
  - pose proof (pow2_pos (emin g - emin f) ltac:(lia)).
    set (N := signed s m * 2 ^ q * 2 ^ (emin g - emin f)).
    assert (HaN : Z.abs N = m * 2 ^ (q + (emin g - emin f))).
    { unfold N. rewrite Z.abs_mul, (abs_w s m q), (Z.abs_eq (2 ^ (emin g - emin f))) by lia.
      rewrite pow2_add by lia. ring. }
    assert (E : m * 2 ^ Z.max (q + 1 + emin g - emin f) 0 * 1 =
                2 * Z.abs N * 2 ^ Z.max (- (q + 1 + emin g - emin f)) 0).
    { rewrite HaN. apply (exact_eq _ (q + (emin g - emin f)) 0); [lia | lia | lia | reflexivity]. }
    pose proof (pow2_pos (q + (emin g - emin f)) ltac:(lia)).
    destruct (exact_cell_correct (Z.abs N) 1 m (q + 1 + emin g - emin f) ltac:(lia) ltac:(lia) E)
      as (Hc & He & Hn & Hfine).
    apply finish_triple; [| nia | lia | exact Hc | exact He | exact Hn | exact Hfine].
    unfold N. destruct s; cbn [signed]; symmetry; first [apply Z.ltb_lt | apply Z.ltb_ge]; nia.
  - pose proof (pow2_pos (emin f - emin g) ltac:(lia)).
    set (N := signed s m * 2 ^ q).
    assert (HaN : Z.abs N = m * 2 ^ q) by (unfold N; apply abs_w; lia).
    assert (E : m * 2 ^ Z.max (q + 1 + emin g - emin f) 0 * 2 ^ (emin f - emin g) =
                2 * Z.abs N * 2 ^ Z.max (- (q + 1 + emin g - emin f)) 0).
    { rewrite HaN. apply (exact_eq _ q (emin f - emin g)); [lia | lia | lia | reflexivity]. }
    destruct (exact_cell_correct (Z.abs N) (2 ^ (emin f - emin g)) m (q + 1 + emin g - emin f)
                ltac:(lia) ltac:(lia) E) as (Hc & He & Hn & Hfine).
    apply finish_triple; [| nia | lia | exact Hc | exact He | exact Hn | exact Hfine].
    unfold N. symmetry. apply sign_w; lia.
Qed.

End Kernel.

(* The fields of an encoding b = sbit s + (E hp + T) (FloatEncode.v), and the
   operand they hold. *)
Definition fsign (f : format) (b : Z) : bool := b / span f =? 1.
Definition fexp (f : format) (b : Z) : Z := b mod span f / hp f.
Definition ffrac (f : format) (b : Z) : Z := b mod span f mod hp f.
Definition kfin_m (f : format) (b : Z) : Z := if fexp f b =? 0 then ffrac f b else hp f + ffrac f b.
Definition kfin_q (f : format) (b : Z) : Z := if fexp f b =? 0 then 0 else fexp f b - 1.

Inductive kclass : Type := CNaN | CInf | CZero | CFin.

Definition classify (f : format) (b : Z) : kclass :=
  if fexp f b =? top f then (if ffrac f b =? 0 then CInf else CNaN)
  else if (fexp f b =? 0) && (ffrac f b =? 0) then CZero else CFin.

Definition knan (f : format) : Z := top f * hp f + hp f / 2.
Definition kinf (f : format) (s : bool) : Z := sbit f s + top f * hp f.

Definition kadd (f : format) (x y : Z) : Z :=
  match classify f x, classify f y with
  | CNaN, _ | _, CNaN => knan f
  | CInf, CInf => if Bool.eqb (fsign f x) (fsign f y) then x else knan f
  | CInf, _ => x
  | _, CInf => y
  | CZero, CZero => sbit f (fsign f x && fsign f y)
  | CZero, CFin => y
  | CFin, CZero => x
  | CFin, CFin => kadd_fin f (fsign f x) (kfin_m f x) (kfin_q f x) (fsign f y) (kfin_m f y) (kfin_q f y)
  end.

Definition kneg (f : format) (x : Z) : Z :=
  match classify f x with
  | CNaN => x
  | _ => if fsign f x then x - span f else x + span f
  end.

Definition ksub (f : format) (x y : Z) : Z := kadd f x (kneg f y).

Definition kmul (f : format) (x y : Z) : Z :=
  match classify f x, classify f y with
  | CNaN, _ | _, CNaN => knan f
  | CInf, CZero | CZero, CInf => knan f
  | CInf, _ | _, CInf => kinf f (xorb (fsign f x) (fsign f y))
  | CZero, _ | _, CZero => sbit f (xorb (fsign f x) (fsign f y))
  | CFin, CFin => kmul_fin f (fsign f x) (kfin_m f x) (kfin_q f x) (fsign f y) (kfin_m f y) (kfin_q f y)
  end.

Definition kdiv (f : format) (x y : Z) : Z :=
  match classify f x, classify f y with
  | CNaN, _ | _, CNaN => knan f
  | CInf, CInf => knan f
  | CInf, _ => kinf f (xorb (fsign f x) (fsign f y))
  | _, CInf => sbit f (xorb (fsign f x) (fsign f y))
  | CZero, CZero => knan f
  | _, CZero => kinf f (xorb (fsign f x) (fsign f y))
  | CZero, CFin => sbit f (xorb (fsign f x) (fsign f y))
  | CFin, CFin => kdiv_fin f (fsign f x) (kfin_m f x) (kfin_q f x) (fsign f y) (kfin_m f y) (kfin_q f y)
  end.

Definition kconvert (g f : format) (x : Z) : Z :=
  match classify g x with
  | CNaN => knan f
  | CInf => kinf f (fsign g x)
  | CZero => sbit f (fsign g x)
  | CFin => kconvert_fin g f (fsign g x) (kfin_m g x) (kfin_q g x)
  end.

(* Order: a non-NaN encoding's sign and magnitude bits, read as a signed
   integer; the zeros both read 0. *)
Definition key (f : format) (b : Z) : Z := signed (fsign f b) (b mod span f).

Definition kcompare (f : format) (x y : Z) : option comparison :=
  match classify f x, classify f y with
  | CNaN, _ | _, CNaN => None
  | _, _ => Some (Z.compare (key f x) (key f y))
  end.

Definition ksignbit (f : format) (x : Z) : bool :=
  match classify f x with CNaN => false | _ => fsign f x end.

Definition ktrunc (f : format) (x : Z) : Z :=
  match classify f x with
  | CFin =>
      signed (fsign f x)
        (if - emin f <=? kfin_q f x then kfin_m f x * 2 ^ (kfin_q f x + emin f)
         else kfin_m f x / 2 ^ (- emin f - kfin_q f x))
  | _ => 0
  end.

Lemma compare_iff a b c d : (a < b <-> c < d) -> (a = b <-> c = d) -> Z.compare a b = Z.compare c d.
Proof. intros H1 H2. destruct (Z.compare_spec a b), (Z.compare_spec c d); try reflexivity; exfalso; lia. Qed.

Lemma compare_signed s1 s2 a1 a2 r1 r2 :
  0 <= r1 -> 0 <= r2 -> 0 <= a1 -> 0 <= a2 ->
  (r1 < r2 -> a1 < a2) -> (r2 < r1 -> a2 < a1) -> (r1 = r2 -> a1 = a2) ->
  (a1 = 0 <-> r1 = 0) -> (a2 = 0 <-> r2 = 0) ->
  Z.compare (signed s1 a1) (signed s2 a2) = Z.compare (signed s1 r1) (signed s2 r2).
Proof. intros. apply compare_iff; destruct s1, s2; cbn [signed]; lia. Qed.

Lemma fcompare_finite x y :
  is_finite x = true -> is_finite y = true -> fcompare x y = Some (Z.compare (units x) (units y)).
Proof. destruct x, y; cbn [is_finite]; intros Hx Hy; try discriminate; reflexivity. Qed.

Section Bits.

Variable f : format.

Lemma canonical_range b : canonicalb f b = true -> 0 <= b < 2 * span f.
Proof.
  unfold canonicalb. intros H. apply andb_prop in H as [H _]. apply andb_prop in H as [H0 H1].
  apply Z.leb_le in H0. apply Z.ltb_lt in H1. lia.
Qed.

Lemma fields_range b : 0 <= fexp f b <= top f /\ 0 <= ffrac f b < hp f /\
  b mod span f = fexp f b * hp f + ffrac f b.
Proof.
  pose proof (hp_ge_2 f). pose proof (span_eq f). pose proof (span_pos f).
  pose proof (Z.mod_pos_bound b (span f) ltac:(lia)) as Hr.
  unfold fexp, ffrac. set (r := b mod span f) in *.
  pose proof (Z.mod_pos_bound r (hp f) ltac:(lia)).
  pose proof (Z.div_mod r (hp f) ltac:(lia)).
  split; [split; [apply Z.div_pos; lia | apply Z.lt_succ_r, Z.div_lt_upper_bound; lia] |].
  split; [lia | lia].
Qed.

Lemma decode_view b :
  0 <= b < 2 * span f ->
  decode f b =
  match classify f b with
  | CNaN => FNaN
  | CInf => FInf (fsign f b)
  | CZero => FZero (fsign f b)
  | CFin => FFin (signed (fsign f b) (kfin_m f b) * 2 ^ kfin_q f b)
  end.
Proof.
  intros Hb. pose proof (hp_ge_2 f). destruct (fields_range b) as (HE & HT & _).
  unfold decode, classify, kfin_m, kfin_q. fold (fsign f b) (fexp f b) (ffrac f b).
  set (E := fexp f b) in *. set (T := ffrac f b) in *. unfold value_of, mag.
  destruct (Z.eqb_spec E (top f)) as [Et|Et]; [destruct (T =? 0); reflexivity|].
  destruct (Z.eqb_spec E 0) as [E0|E0]; destruct (Z.eqb_spec T 0) as [T0|T0]; cbn [andb].
  - try rewrite T0; reflexivity.
  - replace (T =? 0) with false by (symmetry; apply Z.eqb_neq; exact T0).
    destruct (fsign f b); cbn [signed]; rewrite Z.pow_0_r, Z.mul_1_r; reflexivity.
  - pose proof (pow2_pos (E - 1) ltac:(lia)).
    replace ((hp f + T) * 2 ^ (E - 1) =? 0) with false by (symmetry; apply Z.eqb_neq; nia).
    destruct (fsign f b); cbn [signed]; f_equal; ring.
  - pose proof (pow2_pos (E - 1) ltac:(lia)).
    replace ((hp f + T) * 2 ^ (E - 1) =? 0) with false by (symmetry; apply Z.eqb_neq; nia).
    destruct (fsign f b); cbn [signed]; f_equal; ring.
Qed.

Lemma operand_view b :
  classify f b = CFin -> operand f (kfin_m f b) (kfin_q f b).
Proof.
  pose proof (hp_ge_2 f). pose proof (pow2_prec_hp f) as Hp. pose proof (gmax_ge_0 f).
  destruct (fields_range b) as (HE & HT & _).
  unfold classify, operand, kfin_m, kfin_q. change (2 ^ (prec f - 1)) with (hp f).
  set (E := fexp f b) in *. set (T := ffrac f b) in *. unfold top in HE |- *.
  destruct (Z.eqb_spec E (gmax f + 2)) as [Et|Et]; [destruct (T =? 0); discriminate|].
  destruct (Z.eqb_spec E 0) as [E0|E0]; destruct (Z.eqb_spec T 0) as [T0|T0]; cbn [andb];
    intros Hc; try discriminate Hc; lia.
Qed.

Lemma fin_sign b :
  classify f b = CFin -> (signed (fsign f b) (kfin_m f b) * 2 ^ kfin_q f b <? 0) = fsign f b.
Proof.
  intros H. destruct (operand_view b H) as (Hm & Hq & _). apply sign_w; lia.
Qed.

Lemma round_exact1 z w : w <> 0 -> representable f w -> round f z w 1 = FFin w.
Proof. intros Hw Hr. rewrite <- (Z.mul_1_r w) at 1. apply round_exact; auto; lia. Qed.

Lemma round_zero z D : round f z 0 D = FZero z.
Proof. reflexivity. Qed.

Lemma fneg_valid x : valid f x -> valid f (fneg x).
Proof.
  destruct x as [s|s| |w]; cbn [fneg valid]; auto.
  intros [Hw Hr]. split; [lia | apply (proj2 (representable_opp f w)); exact Hr].
Qed.

Theorem kadd_correct x y :
  canonicalb f x = true -> canonicalb f y = true ->
  kadd f x y = encode f (fadd f (decode f x) (decode f y)).
Proof.
  intros Hx Hy. pose proof (decode_encode f x Hx) as Ex. pose proof (decode_encode f y Hy) as Ey.
  pose proof (decode_valid f x) as Wx. pose proof (decode_valid f y) as Wy.
  pose proof (operand_view x) as Ox. pose proof (operand_view y) as Oy.
  rewrite (decode_view x (canonical_range x Hx)) in *. rewrite (decode_view y (canonical_range y Hy)) in *.
  unfold kadd. revert Ex Ey Wx Wy Ox Oy.
  destruct (classify f x), (classify f y); intros Ex Ey Wx Wy Ox Oy; cbn [valid] in Wx, Wy;
    try (apply kadd_fin_correct; [apply Ox | apply Oy]; reflexivity);
    unfold fadd, eval; cbn [add_outcome units signbit];
    try (destruct (Bool.eqb (fsign f x) (fsign f y)));
    try rewrite Z.add_0_l; try rewrite Z.add_0_r;
    first [ reflexivity
          | symmetry; exact Ex | symmetry; exact Ey
          | rewrite (round_exact1 _ _ (proj1 Wy) (proj2 Wy)); symmetry; exact Ey
          | rewrite (round_exact1 _ _ (proj1 Wx) (proj2 Wx)); symmetry; exact Ex ].
Qed.

Lemma encode_neg x : valid f x -> is_nan x = false ->
  encode f (fneg x) = if signbit x then encode f x - span f else encode f x + span f.
Proof.
  destruct x as [s|s| |w]; cbn [fneg encode signbit is_nan valid]; intros Hv Hn;
    try discriminate Hn.
  - destruct s; cbn [negb sbit]; ring.
  - destruct s; cbn [negb sbit]; ring.
  - destruct Hv as [Hw _]. rewrite (cexp_opp f), (sig_opp f).
    destruct (Z.ltb_spec w 0), (Z.ltb_spec (- w) 0); try lia; cbn [sbit]; ring.
Qed.

Theorem kneg_correct x : canonicalb f x = true -> kneg f x = encode f (fneg (decode f x)).
Proof.
  intros Hx. pose proof (decode_encode f x Hx) as Ex. pose proof (decode_valid f x) as Wx.
  pose proof (fin_sign x) as Sx.
  assert (Hneg : forall s, is_nan (decode f x) = false -> signbit (decode f x) = s ->
                 encode f (fneg (decode f x)) = if s then x - span f else x + span f).
  { intros s Hn Hs. rewrite (encode_neg _ Wx Hn), Hs, Ex. reflexivity. }
  pose proof (decode_view x (canonical_range x Hx)) as V.
  unfold kneg. revert Hneg Ex Sx. rewrite V. destruct (classify f x); intros Hneg Ex Sx.
  - symmetry. exact Ex.
  - symmetry. apply Hneg; reflexivity.
  - symmetry. apply Hneg; reflexivity.
  - symmetry. apply Hneg; [reflexivity|]. cbn [signbit]. apply Sx. reflexivity.
Qed.

Theorem ksub_correct x y :
  canonicalb f x = true -> canonicalb f y = true ->
  ksub f x y = encode f (fsub f (decode f x) (decode f y)).
Proof.
  intros Hx Hy. unfold ksub, fsub. rewrite (kneg_correct y Hy).
  assert (Hv : valid f (fneg (decode f y))) by (apply fneg_valid; apply decode_valid).
  rewrite (kadd_correct x _ Hx (encode_canonical f _ Hv)), (encode_decode f _ Hv). reflexivity.
Qed.

Theorem kmul_correct x y :
  canonicalb f x = true -> canonicalb f y = true ->
  kmul f x y = encode f (fmul f (decode f x) (decode f y)).
Proof.
  intros Hx Hy. pose proof (operand_view x) as Ox. pose proof (operand_view y) as Oy.
  pose proof (fin_sign x) as Sx. pose proof (fin_sign y) as Sy.
  rewrite (decode_view x (canonical_range x Hx)), (decode_view y (canonical_range y Hy)).
  unfold kmul. revert Ox Oy Sx Sy.
  destruct (classify f x), (classify f y); intros Ox Oy Sx Sy;
    try (apply kmul_fin_correct; [apply Ox | apply Oy]; reflexivity);
    try specialize (Sx eq_refl); try specialize (Sy eq_refl);
    unfold fmul, eval; cbn [mul_outcome units signbit];
    try rewrite Sx; try rewrite Sy; try rewrite Z.mul_0_r; reflexivity.
Qed.

Theorem kdiv_correct x y :
  canonicalb f x = true -> canonicalb f y = true ->
  kdiv f x y = encode f (fdiv f (decode f x) (decode f y)).
Proof.
  intros Hx Hy. pose proof (operand_view x) as Ox. pose proof (operand_view y) as Oy.
  pose proof (fin_sign x) as Sx. pose proof (fin_sign y) as Sy.
  rewrite (decode_view x (canonical_range x Hx)), (decode_view y (canonical_range y Hy)).
  unfold kdiv. revert Ox Oy Sx Sy.
  destruct (classify f x), (classify f y); intros Ox Oy Sx Sy;
    try (apply kdiv_fin_correct; [apply Ox | apply Oy]; reflexivity);
    try specialize (Sx eq_refl); try specialize (Sy eq_refl);
    unfold fdiv, eval; cbn [div_outcome units signbit];
    try rewrite Sx; try rewrite Sy; reflexivity.
Qed.

Theorem classify_correct b :
  0 <= b < 2 * span f ->
  is_nan (decode f b) = match classify f b with CNaN => true | _ => false end /\
  is_inf (decode f b) = match classify f b with CInf => true | _ => false end /\
  is_finite (decode f b) = match classify f b with CZero | CFin => true | _ => false end /\
  signbit (decode f b) = ksignbit f b.
Proof.
  intros Hb. pose proof (fin_sign b) as Sb. unfold ksignbit. rewrite (decode_view b Hb). revert Sb.
  destruct (classify f b); intros Sb; repeat split; cbn [signbit]; try reflexivity. apply Sb. reflexivity.
Qed.

Lemma mag_lt e1 t1 e2 t2 :
  0 <= e1 -> 0 <= e2 -> 0 <= t1 < hp f -> 0 <= t2 < hp f ->
  e1 * hp f + t1 < e2 * hp f + t2 -> mag f e1 t1 < mag f e2 t2.
Proof.
  intros He1 He2 Ht1 Ht2 Hlt. pose proof (hp_ge_2 f).
  assert (Hle : e1 <= e2).
  { destruct (field_div f e1 t1 Ht1) as [D1 _]. destruct (field_div f e2 t2 Ht2) as [D2 _].
    rewrite <- D1, <- D2. apply Z.div_le_mono; lia. }
  unfold mag.
  destruct (Z.eq_dec e1 e2) as [->|Hne].
  - destruct (Z.eqb_spec e2 0); [lia|]. pose proof (pow2_pos (e2 - 1) ltac:(lia)). nia.
  - destruct (Z.eqb_spec e2 0) as [|E2]; [lia|]. pose proof (pow2_pos (e2 - 1) ltac:(lia)).
    destruct (Z.eqb_spec e1 0) as [E1|E1].
    + assert (hp f <= (hp f + t2) * 2 ^ (e2 - 1)) by nia. lia.
    + pose proof (pow2_le (e1) (e2 - 1) ltac:(lia)) as Hp.
      pose proof (pow2_pos (e1 - 1) ltac:(lia)).
      assert (Hs : 2 ^ e1 = 2 * 2 ^ (e1 - 1)) by (rewrite <- pow2_succ by lia; f_equal; lia).
      nia.
Qed.

Lemma mag_eq e1 t1 e2 t2 :
  0 <= t1 < hp f -> 0 <= t2 < hp f -> e1 * hp f + t1 = e2 * hp f + t2 -> mag f e1 t1 = mag f e2 t2.
Proof.
  intros H1 H2 E. destruct (field_div f e1 t1 H1) as [A1 B1]. destruct (field_div f e2 t2 H2) as [A2 B2].
  rewrite E in A1, B1. replace e1 with e2 by congruence. replace t1 with t2 by congruence. reflexivity.
Qed.

Lemma mag_zero_iff e t : 0 <= e -> 0 <= t < hp f -> (mag f e t = 0 <-> e * hp f + t = 0).
Proof.
  intros He Ht. pose proof (hp_ge_2 f). unfold mag. destruct (Z.eqb_spec e 0) as [->|E0]; [lia|].
  pose proof (pow2_pos (e - 1) ltac:(lia)). split; intros; nia.
Qed.

Lemma mag_nonneg e t : 0 <= e -> 0 <= t -> 0 <= mag f e t.
Proof.
  intros He Ht. pose proof (hp_ge_2 f). unfold mag. destruct (e =? 0); [lia|].
  destruct (Z.eq_dec e 0) as [->|]; [cbn; nia|]. pose proof (pow2_pos (e - 1) ltac:(lia)). nia.
Qed.

Lemma finite_view b :
  0 <= b < 2 * span f -> classify f b = CZero \/ classify f b = CFin ->
  fexp f b < top f /\ is_finite (decode f b) = true /\
  units (decode f b) = signed (fsign f b) (mag f (fexp f b) (ffrac f b)).
Proof.
  intros Hb Hc. destruct (fields_range b) as (HE & HT & _). pose proof (hp_ge_2 f).
  assert (Ht : fexp f b <> top f).
  { intros Et. unfold classify in Hc. rewrite Et, Z.eqb_refl in Hc.
    destruct (ffrac f b =? 0); destruct Hc; discriminate. }
  split; [lia|]. unfold decode, value_of. fold (fsign f b) (fexp f b) (ffrac f b).
  replace (fexp f b =? top f) with false by (symmetry; apply Z.eqb_neq; exact Ht).
  destruct (Z.eqb_spec (mag f (fexp f b) (ffrac f b)) 0) as [M|M]; cbn [is_finite units].
  - rewrite M. destruct (fsign f b); split; reflexivity.
  - split; reflexivity.
Qed.

Lemma inf_view b :
  0 <= b < 2 * span f -> classify f b = CInf ->
  key f b = signed (fsign f b) (top f * hp f) /\ decode f b = FInf (fsign f b).
Proof.
  intros Hb Hc. destruct (fields_range b) as (HE & HT & Hr).
  split; [|rewrite (decode_view b Hb), Hc; reflexivity].
  unfold key. rewrite Hr. unfold classify in Hc.
  destruct (Z.eqb_spec (fexp f b) (top f)) as [Et|Et]; [|destruct (_ && _); discriminate].
  destruct (Z.eqb_spec (ffrac f b) 0) as [T0|T0]; [|discriminate]. rewrite Et, T0, Z.add_0_r. reflexivity.
Qed.

(* Isolate the finite-key arithmetic before the 16-way classification
   split. Later sign comparisons are linear in these two key magnitudes. *)
Local Lemma finite_key_bound e t :
  0 <= e < top f -> 0 <= t < hp f ->
  0 <= e * hp f + t < top f * hp f.
Proof.
  intros He Hfrac. pose proof (hp_ge_2 f) as Hh.
  assert (HE : 0 <= e * hp f) by (apply Z.mul_nonneg_nonneg; lia).
  assert (HU : (e+1)*hp f <= top f*hp f) by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z.mul_add_distr_r, Z.mul_1_l in HU. lia.
Qed.

Theorem kcompare_correct x y :
  0 <= x < 2 * span f -> 0 <= y < 2 * span f ->
  kcompare f x y = fcompare (decode f x) (decode f y).
Proof.
  intros Rx Ry. pose proof (hp_ge_2 f) as Hh. pose proof (top_ge_2 f) as Ht.
  destruct (fields_range x) as (HEx & HTx & Hrx). destruct (fields_range y) as (HEy & HTy & Hry).
  pose proof (decode_view x Rx) as Vx. pose proof (decode_view y Ry) as Vy.
  pose proof (finite_view x Rx) as Fx. pose proof (finite_view y Ry) as Fy.
  pose proof (inf_view x Rx) as Ix. pose proof (inf_view y Ry) as Iy.
  assert (HR : 0 < top f * hp f) by (apply Z.mul_pos_pos; lia).
  unfold kcompare. revert Vx Vy Fx Fy Ix Iy.
  destruct (classify f x) eqn:Cx, (classify f y) eqn:Cy; intros Vx Vy Fx Fy Ix Iy;
    rewrite ?Vx, ?Vy; try reflexivity;
    try (destruct (Ix eq_refl) as [Kx _]); try (destruct (Iy eq_refl) as [Ky _]);
    try (destruct (Fx (or_introl eq_refl)) as (Lx & _));
    try (destruct (Fx (or_intror eq_refl)) as (Lx & _));
    try (destruct (Fy (or_introl eq_refl)) as (Ly & _));
    try (destruct (Fy (or_intror eq_refl)) as (Ly & _)).
  all: try (cbn [fcompare]; f_equal; rewrite Kx, Ky;
            destruct (fsign f x), (fsign f y); cbn [signed Bool.eqb];
            first [apply Z.compare_refl | apply Z.compare_lt_iff | apply Z.compare_gt_iff]; lia).
  all: try (pose proof (finite_key_bound (fexp f y) (ffrac f y) ltac:(lia) HTy) as BY;
            cbn [fcompare]; f_equal; rewrite Kx; unfold key; rewrite Hry;
            destruct (fsign f x), (fsign f y); cbn [signed];
            first [apply Z.compare_lt_iff | apply Z.compare_gt_iff]; first [lia | nia]).
  all: try (pose proof (finite_key_bound (fexp f x) (ffrac f x) ltac:(lia) HTx) as BX;
            cbn [fcompare]; f_equal; rewrite Ky; unfold key; rewrite Hrx;
            destruct (fsign f x), (fsign f y); cbn [signed];
            first [apply Z.compare_lt_iff | apply Z.compare_gt_iff]; first [lia | nia]).
  all: rewrite <- Vx, <- Vy.
  all: destruct (Fx ltac:(auto)) as (LX & Fnx & Ux); destruct (Fy ltac:(auto)) as (LY & Fny & Uy).
  all: pose proof (finite_key_bound (fexp f x) (ffrac f x) ltac:(lia) HTx) as BX;
       pose proof (finite_key_bound (fexp f y) (ffrac f y) ltac:(lia) HTy) as BY.
  all: rewrite (fcompare_finite _ _ Fnx Fny), Ux, Uy; f_equal; unfold key; rewrite Hrx, Hry.
  all: symmetry; apply compare_signed; try (apply mag_nonneg; lia).
  all: try (intros; apply mag_lt; lia).
  all: try (intros; apply mag_eq; lia).
  all: try (apply mag_zero_iff; lia).
  all: first [lia | nia].
Qed.

Theorem ktrunc_correct x : 0 <= x < 2 * span f -> ktrunc f x = trunc f (decode f x).
Proof.
  intros Rx. pose proof (operand_view x) as Ox. pose proof (emin_le_0 f) as He.
  unfold ktrunc, trunc. rewrite (decode_view x Rx). revert Ox.
  destruct (classify f x); intros Ox; try reflexivity.
  destruct (Ox eq_refl) as (Hm & Hq & _). cbn [units].
  set (s := fsign f x). set (m := kfin_m f x). set (q := kfin_q f x).
  pose proof (pow2_pos q ltac:(lia)) as Hq2. pose proof (pow2_pos (- emin f) ltac:(lia)) as Hu.
  rewrite (abs_w s m q) by lia.
  assert (Hs : Z.sgn (signed s m * 2 ^ q) = if s then -1 else 1)
    by (destruct s; cbn [signed]; [apply Z.sgn_neg | apply Z.sgn_pos]; nia).
  rewrite Hs. destruct (Z.leb_spec (- emin f) q) as [Hle|Hgt].
  - replace (m * 2 ^ q) with (m * 2 ^ (q + emin f) * 2 ^ (- emin f))
      by (rewrite <- Z.mul_assoc, <- pow2_add by lia; f_equal; f_equal; lia).
    rewrite Z.div_mul by lia. destruct s; cbn [signed]; ring.
  - replace (2 ^ (- emin f)) with (2 ^ (- emin f - q) * 2 ^ q)
      by (rewrite <- pow2_add by lia; f_equal; lia).
    rewrite Z.div_mul_cancel_r by lia. destruct s; cbn [signed]; ring.
Qed.

(* The integer a wide shift leaves modulo 2^w: none, once the shift reaches w. *)
Lemma shift_wrap m k w : 0 <= w <= k -> (m * 2 ^ k) mod 2 ^ w = 0.
Proof.
  intros Hw. replace (2 ^ k) with (2 ^ (k - w) * 2 ^ w) by (rewrite <- pow2_add by lia; f_equal; lia).
  rewrite Z.mul_assoc. apply Z.mod_mul. pose proof (pow2_pos w ltac:(lia)). lia.
Qed.

(* Width: every intermediate integer of an operation on operands of the format
   is below 2^(2 prec + 3), 2^109 for binary64. *)
Lemma kadd_width sa ma sb mb d :
  0 <= ma < 2 ^ prec f -> 0 <= mb < 2 ^ prec f -> 0 <= d <= prec f + 2 ->
  Z.abs (signed sa ma * 2 ^ d + signed sb mb) < 2 ^ (2 * prec f + 3).
Proof.
  intros Ha Hb Hd. pose proof (prec_ge_2 f).
  assert (Hw : 2 ^ (2 * prec f + 3) = 2 ^ prec f * 2 ^ (prec f + 3)) by (rewrite <- pow2_add by lia; f_equal; lia).
  pose proof (pow2_le d (prec f + 2) Hd) as Hle.
  assert (Hs : 2 ^ (prec f + 3) = 2 * 2 ^ (prec f + 2)) by (rewrite <- pow2_succ by lia; f_equal; lia).
  pose proof (pow2_pos d ltac:(lia)). pose proof (pow2_pos (prec f + 2) ltac:(lia)).
  destruct sa, sb; cbn [signed]; nia.
Qed.

Lemma kmul_width mx my : 0 <= mx < 2 ^ prec f -> 0 <= my < 2 ^ prec f -> mx * my < 2 ^ (2 * prec f).
Proof.
  intros Hx Hy. pose proof (prec_ge_2 f).
  replace (2 * prec f) with (prec f + prec f) by lia. rewrite pow2_add by lia. nia.
Qed.

Lemma kdiv_width mx my :
  0 < mx < 2 ^ prec f -> 0 < my < 2 ^ prec f ->
  mx * 2 ^ (prec f + 1 + Z.log2 my - Z.log2 mx) < 2 ^ (2 * prec f + 1) /\
  mx * 2 ^ (prec f + 1 + Z.log2 my - Z.log2 mx) / my < 2 ^ (prec f + 2).
Proof.
  intros Hx Hy. pose proof (prec_ge_2 f).
  pose proof (Z.log2_spec mx ltac:(lia)) as [_ Hx1]. pose proof (Z.log2_spec my ltac:(lia)) as [Hy0 _].
  assert (Hly : Z.log2 my < prec f) by (apply (proj1 (Z.log2_lt_pow2 my (prec f) ltac:(lia))); lia).
  assert (Hlx : Z.log2 mx < prec f) by (apply (proj1 (Z.log2_lt_pow2 mx (prec f) ltac:(lia))); lia).
  pose proof (Z.log2_nonneg mx). pose proof (Z.log2_nonneg my).
  set (K := prec f + 1 + Z.log2 my - Z.log2 mx).
  assert (HA : mx * 2 ^ K < 2 ^ (prec f + 2) * 2 ^ Z.log2 my).
  { rewrite <- pow2_add by lia.
    replace (prec f + 2 + Z.log2 my) with (Z.succ (Z.log2 mx) + K) by (unfold K; lia).
    rewrite pow2_add by (unfold K; lia). pose proof (pow2_pos K ltac:(unfold K; lia)). nia. }
  split.
  - assert (2 ^ (prec f + 2) * 2 ^ Z.log2 my <= 2 ^ (2 * prec f + 1)); [|lia].
    rewrite <- pow2_add by lia. apply pow2_le. lia.
  - apply Z.div_lt_upper_bound; [lia|]. pose proof (pow2_pos (prec f + 2) ltac:(lia)). nia.
Qed.

Lemma norm_width n e : 0 < n < 2 ^ prec f -> 0 <= e -> fst (norm f n e) < 2 ^ (prec f + 1).
Proof.
  intros Hn He. pose proof (prec_ge_2 f). unfold norm.
  destruct ((e =? 0) || (2 ^ prec f <=? n)); cbn [fst].
  - pose proof (pow2_le (prec f) (prec f + 1) ltac:(lia)). lia.
  - pose proof (Z.log2_spec n (proj1 Hn)) as [_ Hn1].
    assert (Hl : Z.log2 n < prec f) by (apply (proj1 (Z.log2_lt_pow2 n (prec f) ltac:(lia))); lia).
    pose proof (Z.log2_nonneg n).
    pose proof (pow2_le (Z.min e (prec f - Z.log2 n)) (prec f - Z.log2 n) ltac:(lia)).
    assert (Hs : 2 ^ (prec f + 1) = 2 ^ Z.succ (Z.log2 n) * 2 ^ (prec f - Z.log2 n))
      by (rewrite <- pow2_add by lia; f_equal; lia).
    pose proof (pow2_pos (Z.min e (prec f - Z.log2 n)) ltac:(lia)). nia.
Qed.

End Bits.

Theorem kconvert_correct g f x :
  canonicalb g x = true -> kconvert g f x = encode f (fconvert g f (decode g x)).
Proof.
  intros Hx. pose proof (operand_view g x) as Ox.
  rewrite (decode_view g x (canonical_range g x Hx)). unfold kconvert. revert Ox.
  destruct (classify g x); intros Ox; try reflexivity.
  apply kconvert_fin_correct. apply Ox. reflexivity.
Qed.
