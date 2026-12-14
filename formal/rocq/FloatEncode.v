(* The kernel's literal of a floating-point value (RFC 0030): the format's IEEE
   754 interchange encoding, one integer packing a sign bit, a biased exponent
   field e and a trailing significand field t, with a single NaN.

     b = s * span + e * hp + t        0 <= t < hp, 0 <= e <= top, s in {0, 1}

   hp = 2^(prec-1) is the weight of e's least bit, top = gmax + 2 the exponent
   field of the infinities and NaN (all ones), span = (top + 1) * hp the weight
   of the sign bit: for binary64 2^52, 2047 and 2^63, for binary32 2^23, 255
   and 2^31. The value is that of IEEE 754 3.4: e = top is an infinity when
   t = 0 and NaN otherwise; e = 0 is t units (a zero or a subnormal); any
   other e is (hp + t) * 2^(e-1) units. A NaN's encoding is canonical only as
   top * hp + hp / 2, the positive quiet NaN with no payload.

   Proven: every encoding denotes a value of the format (decode_valid); the
   encoding of a value is canonical and denotes it (encode_canonical,
   encode_decode); a canonical encoding is the encoding of what it denotes
   (decode_encode). So canonical encodings and values correspond one to one,
   and two literals are the same value exactly when their encodings are the
   same integer. *)

From Stdlib Require Import ZArith Lia Bool.
From CppL Require Import FloatRound FloatOps.
Open Scope Z_scope.

Definition hp (f : format) : Z := 2 ^ (prec f - 1).
Definition top (f : format) : Z := gmax f + 2.
Definition span (f : format) : Z := (top f + 1) * hp f.
Definition sbit (f : format) (s : bool) : Z := if s then span f else 0.

(* The magnitude, in units, of the exponent and significand fields. *)
Definition mag (f : format) (e t : Z) : Z := if e =? 0 then t else (hp f + t) * 2 ^ (e - 1).

Definition value_of (f : format) (s : bool) (e t : Z) : float :=
  if e =? top f then (if t =? 0 then FInf s else FNaN)
  else if mag f e t =? 0 then FZero s
  else FFin (if s then - mag f e t else mag f e t).

Definition decode (f : format) (b : Z) : float :=
  value_of f (b / span f =? 1) (b mod span f / hp f) (b mod span f mod hp f).

Definition encode (f : format) (x : float) : Z :=
  match x with
  | FZero s => sbit f s
  | FInf s => sbit f s + top f * hp f
  | FNaN => top f * hp f + hp f / 2
  | FFin w => sbit f (w <? 0) + (cexp f w * hp f + sig f w)
  end.

(* In range, and a NaN only as the one NaN. *)
Definition canonicalb (f : format) (b : Z) : bool :=
  (0 <=? b) && (b <? 2 * span f) &&
  (negb (b mod span f / hp f =? top f) || (b mod span f mod hp f =? 0) ||
   (b =? top f * hp f + hp f / 2)).

Section Encoding.

Variable f : format.

Lemma hp_ge_2 : 2 <= hp f.
Proof. exact (pow2_prec_ge_2 f). Qed.

Lemma pow2_prec_hp : 2 ^ prec f = 2 * hp f.
Proof. exact (pow2_prec f). Qed.

Lemma top_ge_2 : 2 <= top f.
Proof. pose proof (gmax_ge_0 f). unfold top. lia. Qed.

Lemma span_eq : span f = top f * hp f + hp f.
Proof. unfold span. ring. Qed.

Lemma span_pos : 0 < span f.
Proof. pose proof hp_ge_2. pose proof top_ge_2. unfold span. nia. Qed.

Lemma divmod a b q r : 0 < b -> 0 <= r < b -> a = q * b + r -> a / b = q /\ a mod b = r.
Proof.
  intros Hb Hr E. split.
  - symmetry. apply (Z.div_unique_pos a b q r); lia.
  - symmetry. apply (Z.mod_unique_pos a b q r); lia.
Qed.

Lemma sbit_div s r :
  0 <= r < span f -> (sbit f s + r) / span f = (if s then 1 else 0) /\ (sbit f s + r) mod span f = r.
Proof.
  intros Hr. pose proof span_pos. apply divmod; [lia | lia |]. destruct s; unfold sbit; lia.
Qed.

Lemma field_div e t : 0 <= t < hp f -> (e * hp f + t) / hp f = e /\ (e * hp f + t) mod hp f = t.
Proof. intros Ht. pose proof hp_ge_2. apply divmod; lia. Qed.

Lemma mag_zero t : mag f 0 t = t.
Proof. reflexivity. Qed.

Lemma mag_pos e t : e <> 0 -> mag f e t = (hp f + t) * 2 ^ (e - 1).
Proof. intros E. unfold mag. rewrite (proj2 (Z.eqb_neq e 0) E). reflexivity. Qed.

Lemma cexp_opp w : cexp f (- w) = cexp f w.
Proof. unfold cexp. rewrite Z.abs_opp. reflexivity. Qed.

Lemma sig_opp w : sig f (- w) = sig f w.
Proof. unfold sig. rewrite Z.abs_opp, cexp_opp. reflexivity. Qed.

(* A nonzero value of the format is its significand times its spacing, the
   significand of prec bits, and of exactly prec bits above the subnormals. *)
Lemma sig_bounds w :
  w <> 0 -> representable f w ->
  Z.abs w = sig f w * 2 ^ cexp f w /\ 0 < sig f w < 2 * hp f /\
  (0 < cexp f w -> hp f <= sig f w) /\ cexp f w <= gmax f.
Proof.
  intros Hw [Hmod Hc]. pose proof (prec_ge_2 f) as Hp2.
  pose proof (cexp_nonneg f w) as Hc0.
  pose proof (pow2_pos (cexp f w) Hc0) as Hpc.
  rewrite <- pow2_prec_hp.
  assert (Ha : 0 < Z.abs w) by lia.
  assert (He : Z.abs w = sig f w * 2 ^ cexp f w).
  { unfold sig. pose proof (Z.div_mod (Z.abs w) (2 ^ cexp f w) ltac:(lia)) as Hdm.
    rewrite Hmod in Hdm. lia. }
  destruct (Z.log2_spec (Z.abs w) Ha) as [Hlo Hhi].
  assert (Hcl : Z.log2 (Z.abs w) - prec f + 1 <= cexp f w) by (unfold cexp; lia).
  split; [exact He|]. split; [split|split].
  - nia.
  - assert (Hup : Z.abs w < 2 ^ prec f * 2 ^ cexp f w).
    { rewrite <- pow2_add by lia. eapply Z.lt_le_trans; [exact Hhi|]. apply pow2_le.
      pose proof (Z.log2_nonneg (Z.abs w)). lia. }
    nia.
  - intros Hcpos. unfold hp.
    assert (Hceq : cexp f w = Z.log2 (Z.abs w) - prec f + 1) by (unfold cexp in *; lia).
    assert (Hlow : 2 ^ (prec f - 1) * 2 ^ cexp f w <= Z.abs w).
    { rewrite <- pow2_add by lia. replace (prec f - 1 + cexp f w) with (Z.log2 (Z.abs w)) by lia.
      exact Hlo. }
    nia.
  - exact Hc.
Qed.

Lemma decode_fields s e t :
  0 <= e <= top f -> 0 <= t < hp f -> decode f (sbit f s + (e * hp f + t)) = value_of f s e t.
Proof.
  intros He Ht. pose proof hp_ge_2. pose proof span_eq.
  assert (Hr : 0 <= e * hp f + t < span f) by nia.
  destruct (sbit_div s (e * hp f + t) Hr) as [Hq Hm].
  destruct (field_div e t Ht) as [He' Ht'].
  unfold decode. rewrite Hq, Hm, He', Ht'. destruct s; reflexivity.
Qed.

Lemma fields_of b :
  0 <= b < 2 * span f ->
  exists s e t, b = sbit f s + (e * hp f + t) /\ 0 <= e <= top f /\ 0 <= t < hp f.
Proof.
  intros Hb. pose proof hp_ge_2. pose proof span_eq. pose proof span_pos. pose proof top_ge_2.
  pose proof (Z.div_mod b (span f) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound b (span f) ltac:(lia)) as Hr.
  assert (Hq0 : 0 <= b / span f) by (apply Z.div_pos; lia).
  assert (Hq1 : b / span f < 2) by (apply Z.div_lt_upper_bound; lia).
  pose proof (Z.div_mod (b mod span f) (hp f) ltac:(lia)) as Hdm'.
  pose proof (Z.mod_pos_bound (b mod span f) (hp f) ltac:(lia)) as Ht.
  assert (He0 : 0 <= b mod span f / hp f) by (apply Z.div_pos; lia).
  assert (He1 : b mod span f / hp f < top f + 1) by (apply Z.div_lt_upper_bound; lia).
  exists (b / span f =? 1), (b mod span f / hp f), (b mod span f mod hp f).
  split; [|split; lia].
  destruct (Z.eqb_spec (b / span f) 1) as [Q|Q]; unfold sbit.
  - rewrite Q in Hdm. lia.
  - assert (Q0 : b / span f = 0) by lia. rewrite Q0 in Hdm. lia.
Qed.

Lemma value_of_valid s e t : 0 <= e <= top f -> 0 <= t < hp f -> valid f (value_of f s e t).
Proof.
  intros He Ht. pose proof hp_ge_2. pose proof pow2_prec_hp as Hp. pose proof (gmax_ge_0 f).
  unfold value_of. destruct (e =? top f) eqn:Etop; [destruct (t =? 0); exact I|].
  apply Z.eqb_neq in Etop.
  destruct (mag f e t =? 0) eqn:Hm; [exact I|]. apply Z.eqb_neq in Hm.
  assert (Hr : representable f (mag f e t)).
  { unfold mag. destruct (Z.eqb_spec e 0) as [E0|E0].
    - replace t with (t * 2 ^ 0) by (rewrite Z.pow_0_r; ring). apply representable_intro; lia.
    - apply representable_intro; [lia|]. unfold top in *. lia. }
  cbn [valid]. split; [destruct s; lia|].
  destruct s; [apply (proj2 (representable_opp f _))|]; exact Hr.
Qed.

Theorem decode_valid b : valid f (decode f b).
Proof.
  pose proof hp_ge_2. pose proof span_eq. pose proof span_pos. pose proof top_ge_2.
  unfold decode.
  pose proof (Z.mod_pos_bound b (span f) ltac:(lia)) as Hr.
  pose proof (Z.mod_pos_bound (b mod span f) (hp f) ltac:(lia)) as Ht.
  assert (He0 : 0 <= b mod span f / hp f) by (apply Z.div_pos; lia).
  assert (He1 : b mod span f / hp f < top f + 1) by (apply Z.div_lt_upper_bound; lia).
  apply value_of_valid; lia.
Qed.

Lemma encode_fields x :
  valid f x ->
  exists s e t, encode f x = sbit f s + (e * hp f + t) /\ 0 <= e <= top f /\ 0 <= t < hp f /\
    value_of f s e t = x /\ (e = top f -> t = 0 \/ (s = false /\ t = hp f / 2)).
Proof.
  intros Hx. pose proof hp_ge_2 as Hhp. pose proof top_ge_2 as Htop. pose proof (gmax_ge_0 f).
  destruct x as [s|s| |w]; cbn [encode].
  - exists s, 0, 0. split; [lia|]. split; [lia|]. split; [lia|]. split; [|lia].
    unfold value_of. replace (0 =? top f) with false by (symmetry; apply Z.eqb_neq; lia).
    reflexivity.
  - exists s, (top f), 0. split; [lia|]. split; [lia|]. split; [lia|]. split; [|left; reflexivity].
    unfold value_of. rewrite Z.eqb_refl. reflexivity.
  - assert (Hh0 : 0 < hp f / 2) by (apply Z.div_str_pos; lia).
    assert (Hh1 : hp f / 2 < hp f) by (apply Z.div_lt; lia).
    exists false, (top f), (hp f / 2). split; [unfold sbit; lia|]. split; [lia|]. split; [lia|].
    split; [|right; split; reflexivity].
    unfold value_of. rewrite Z.eqb_refl.
    replace (hp f / 2 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - destruct Hx as [Hw Hrep].
    destruct (sig_bounds w Hw Hrep) as (Habs & Hs & Hn & Hg).
    pose proof (cexp_nonneg f w) as Hc0.
    set (c := cexp f w) in *. set (m := sig f w) in *.
    destruct (Z.lt_ge_cases m (hp f)) as [Hsub|Hnorm].
    + assert (Hc : c = 0) by (destruct (Z.eq_dec c 0); [assumption|]; specialize (Hn ltac:(lia)); lia).
      exists (w <? 0), 0, m.
      split; [rewrite Hc; lia|]. split; [lia|]. split; [lia|]. split; [|lia].
      unfold value_of. replace (0 =? top f) with false by (symmetry; apply Z.eqb_neq; lia).
      rewrite mag_zero. replace (m =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      rewrite Hc, Z.pow_0_r, Z.mul_1_r in Habs.
      destruct (Z.ltb_spec w 0); f_equal; lia.
    + exists (w <? 0), (c + 1), (m - hp f).
      split; [lia|]. split; [unfold top; lia|]. split; [lia|]. split; [|intros E; unfold top in E; lia].
      unfold value_of.
      replace (c + 1 =? top f) with false by (symmetry; apply Z.eqb_neq; unfold top; lia).
      rewrite (mag_pos (c + 1) (m - hp f)) by lia.
      replace ((hp f + (m - hp f)) * 2 ^ (c + 1 - 1)) with (Z.abs w)
        by (rewrite Habs; replace (c + 1 - 1) with c by lia; ring).
      replace (Z.abs w =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      destruct (Z.ltb_spec w 0); f_equal; lia.
Qed.

Theorem encode_decode x : valid f x -> decode f (encode f x) = x.
Proof.
  intros Hx. destruct (encode_fields x Hx) as (s & e & t & Henc & He & Ht & Hv & _).
  rewrite Henc, (decode_fields s e t He Ht). exact Hv.
Qed.

Theorem encode_canonical x : valid f x -> canonicalb f (encode f x) = true.
Proof.
  intros Hx. pose proof hp_ge_2. pose proof span_eq. pose proof top_ge_2.
  destruct (encode_fields x Hx) as (s & e & t & Henc & He & Ht & _ & Hnan).
  assert (Hr : 0 <= e * hp f + t < span f) by nia.
  destruct (sbit_div s _ Hr) as [_ Hm]. destruct (field_div e t Ht) as [He' Ht'].
  unfold canonicalb. rewrite Henc, Hm, He', Ht'.
  assert (Hs : 0 <= sbit f s <= span f) by (destruct s; unfold sbit; lia).
  assert (Hb0 : (0 <=? sbit f s + (e * hp f + t)) = true) by (apply Z.leb_le; lia).
  assert (Hb1 : (sbit f s + (e * hp f + t) <? 2 * span f) = true) by (apply Z.ltb_lt; lia).
  rewrite Hb0, Hb1. cbn [andb].
  destruct (Z.eq_dec e (top f)) as [E|E].
  - rewrite E, Z.eqb_refl. destruct (Hnan E) as [T0 | [S0 T0]].
    + rewrite T0. reflexivity.
    + subst s. rewrite T0.
      replace (sbit f false + (top f * hp f + hp f / 2) =? top f * hp f + hp f / 2) with true
        by (symmetry; apply Z.eqb_eq; unfold sbit; lia).
      apply orb_true_r.
  - replace (e =? top f) with false by (symmetry; apply Z.eqb_neq; exact E). reflexivity.
Qed.

Lemma encode_value_of s e t :
  0 <= e <= top f -> 0 <= t < hp f -> (e = top f -> t <> 0 -> s = false /\ t = hp f / 2) ->
  encode f (value_of f s e t) = sbit f s + (e * hp f + t).
Proof.
  intros He Ht Hnan. pose proof hp_ge_2. pose proof top_ge_2. pose proof (prec_ge_2 f).
  pose proof pow2_prec_hp as Hp.
  unfold value_of. destruct (Z.eqb_spec e (top f)) as [Etop|Etop].
  - destruct (Z.eqb_spec t 0) as [T0|T0].
    + cbn [encode]. subst. lia.
    + destruct (Hnan Etop T0) as [-> ->]. cbn [encode]. unfold sbit. subst e. lia.
  - destruct (Z.eqb_spec e 0) as [E0|E0].
    + subst e. rewrite mag_zero. destruct (Z.eqb_spec t 0) as [T0|T0].
      * subst t. cbn [encode]. lia.
      * destruct (sig_mul f t 0 ltac:(lia) ltac:(lia) ltac:(lia)) as [Hc Hs].
        rewrite Z.pow_0_r, Z.mul_1_r in Hc. rewrite Z.pow_0_r, Z.mul_1_r in Hs.
        destruct s; cbn [encode].
        -- rewrite cexp_opp, sig_opp, Hc, Hs.
           replace (- t <? 0) with true by (symmetry; apply Z.ltb_lt; lia). unfold sbit. lia.
        -- rewrite Hc, Hs. replace (t <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
           unfold sbit. lia.
    + rewrite (mag_pos e t E0).
      pose proof (pow2_pos (e - 1) ltac:(lia)) as He1.
      destruct (sig_mul f (hp f + t) (e - 1) ltac:(lia) ltac:(lia) ltac:(unfold hp; lia)) as [Hc Hs].
      set (a := (hp f + t) * 2 ^ (e - 1)) in *.
      assert (Ha : 0 < a) by (unfold a; nia).
      replace (a =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      destruct s; cbn [encode].
      * rewrite cexp_opp, sig_opp, Hc, Hs.
        replace (- a <? 0) with true by (symmetry; apply Z.ltb_lt; lia). unfold sbit. lia.
      * rewrite Hc, Hs. replace (a <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
        unfold sbit. lia.
Qed.

Theorem decode_encode b : canonicalb f b = true -> encode f (decode f b) = b.
Proof.
  intros Hc. pose proof hp_ge_2. pose proof span_eq. pose proof span_pos. pose proof top_ge_2.
  unfold canonicalb in Hc. apply andb_prop in Hc as [Hc Hnan]. apply andb_prop in Hc as [Hb0 Hb1].
  apply Z.leb_le in Hb0. apply Z.ltb_lt in Hb1.
  destruct (fields_of b (conj Hb0 Hb1)) as (s & e & t & Hb & He & Ht).
  assert (Hr : 0 <= e * hp f + t < span f) by nia.
  rewrite Hb in Hnan |- *.
  destruct (sbit_div s _ Hr) as [_ Hm]. destruct (field_div e t Ht) as [He' Ht'].
  rewrite Hm, He', Ht' in Hnan.
  rewrite (decode_fields s e t He Ht). apply encode_value_of; [exact He | exact Ht |].
  intros Etop T0. rewrite Etop, Z.eqb_refl in Hnan. apply Z.eqb_neq in T0. rewrite T0 in Hnan.
  cbn [negb orb] in Hnan. apply Z.eqb_eq in Hnan.
  pose proof (Z.div_mod (hp f) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (hp f) 2 ltac:(lia)).
  assert (0 <= top f * hp f) by nia.
  destruct s; unfold sbit in Hnan; [exfalso; lia | split; [reflexivity | lia]].
Qed.

(* So the kernel compares literals by their encodings. *)
Corollary encode_inj x y : valid f x -> valid f y -> encode f x = encode f y -> x = y.
Proof. intros Hx Hy E. rewrite <- (encode_decode x Hx), <- (encode_decode y Hy), E. reflexivity. Qed.

Corollary decode_inj b1 b2 :
  canonicalb f b1 = true -> canonicalb f b2 = true -> decode f b1 = decode f b2 -> b1 = b2.
Proof. intros H1 H2 E. rewrite <- (decode_encode b1 H1), <- (decode_encode b2 H2), E. reflexivity. Qed.

End Encoding.
