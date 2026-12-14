(* Floating point (SPEC.md 30, FLOAT-001 and FLOAT-002, COVERAGE-012): the
   IEEE 754 binary formats, built over Z with nothing but Coq's standard
   library.

   A finite value of a format is counted in units of the format's least
   subnormal, 2^emin, so every finite value is an integer w, and every exact
   result of an operation on finite values is a quotient N / D of integers.
   This file rounds such a quotient to nearest, ties to even, and proves the
   rounding what IEEE 754 says it is: the result is a value of the format, no
   value of the format is nearer, a tie goes to the even significand, and a
   quotient past the largest finite value by half its spacing or more
   overflows. The result depends on the quotient alone, rounding is monotone,
   and a quotient that is a value of the format rounds to itself. FloatOps.v
   states the operations on these values. *)

From Stdlib Require Import ZArith Lia Bool.
Open Scope Z_scope.

(* A binary format: prec significand bits, the least subnormal 2^emin, and
   the greatest exponent of a unit's power a value's spacing can reach, in
   units: the spacing of the largest binade is 2^gmax units. binary64 is
   prec 53, emin -1074, gmax 2045; binary32 is prec 24, emin -149, gmax 253. *)
Record format := Format {
  prec : Z;
  emin : Z;
  gmax : Z;
  prec_ge_2 : 2 <= prec;
  emin_le_0 : emin <= 0;
  gmax_ge_0 : 0 <= gmax
}.

(* The exponent of w's spacing, in units, and w's significand at it. *)
Definition cexp (f : format) (w : Z) : Z := Z.max 0 (Z.log2 (Z.abs w) - prec f + 1).
Definition sig (f : format) (w : Z) : Z := Z.abs w / 2 ^ cexp f w.

(* w units is a value of the format: a multiple of its spacing, in range. *)
Definition representable (f : format) (w : Z) : Prop :=
  Z.abs w mod 2 ^ cexp f w = 0 /\ cexp f w <= gmax f.
Definition representableb (f : format) (w : Z) : bool :=
  (Z.abs w mod 2 ^ cexp f w =? 0) && (cexp f w <=? gmax f).

(* The largest finite value, and twice the least quotient that overflows. *)
Definition fmax (f : format) : Z := (2 ^ prec f - 1) * 2 ^ gmax f.
Definition threshold (f : format) : Z := 2 * fmax f + 2 ^ gmax f.

(* The exponent of the spacing a positive quotient N / D is rounded at. *)
Definition quantum (f : format) (N D : Z) : Z := Z.max 0 (Z.log2 (N / D) - prec f + 1).

(* Q plus the remainder R out of DL, rounded to nearest, ties to even. *)
Definition rne (Q R DL : Z) : Z :=
  match Z.compare (2 * R) DL with
  | Lt => Q
  | Gt => Q + 1
  | Eq => if Z.even Q then Q else Q + 1
  end.

(* N / D, N and D positive, rounded at its spacing without an upper bound;
   then bounded: None where the rounded value is past the largest finite one. *)
Definition round_unbounded (f : format) (N D : Z) : Z :=
  let L := 2 ^ quantum f N D in
  rne (N / (D * L)) (N mod (D * L)) (D * L) * L.

Definition round_pos (f : format) (N D : Z) : option Z :=
  let w := round_unbounded f N D in
  if fmax f <? w then None else Some w.

(* What correct rounding of N / D is, stated without the algorithm: a value
   of the format no other is nearer to, and on a tie the one whose
   significand is even. Distances are compared multiplied by D. *)
Definition nearest (f : format) (N D w : Z) : Prop :=
  representable f w /\
  forall w', representable f w' -> Z.abs (N - w * D) <= Z.abs (N - w' * D).

Definition ties_even (f : format) (N D w : Z) : Prop :=
  forall w', representable f w' -> w' <> w ->
  Z.abs (N - w * D) = Z.abs (N - w' * D) -> Z.even (sig f w) = true.

Section Rounding.

Variable f : format.

Lemma pow2_pos n : 0 <= n -> 0 < 2 ^ n.
Proof. intros; apply Z.pow_pos_nonneg; lia. Qed.

Lemma pow2_le a b : 0 <= a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros; apply Z.pow_le_mono_r; lia. Qed.

Lemma pow2_add a b : 0 <= a -> 0 <= b -> 2 ^ (a + b) = 2 ^ a * 2 ^ b.
Proof. intros; apply Z.pow_add_r; lia. Qed.

Lemma pow2_succ n : 0 <= n -> 2 ^ (n + 1) = 2 * 2 ^ n.
Proof. intros. rewrite pow2_add by lia. change (2 ^ 1) with 2. ring. Qed.

Lemma pow2_divide a b : 0 <= a <= b -> (2 ^ a | 2 ^ b).
Proof.
  intros H. replace b with (a + (b - a)) by lia. rewrite pow2_add by lia.
  apply Z.divide_factor_l.
Qed.

Lemma pow2_prec : 2 ^ prec f = 2 * 2 ^ (prec f - 1).
Proof.
  pose proof (prec_ge_2 f). rewrite <- pow2_succ by lia. f_equal. lia.
Qed.

Lemma pow2_prec_ge_2 : 2 <= 2 ^ (prec f - 1).
Proof.
  pose proof (prec_ge_2 f). pose proof (pow2_le 1 (prec f - 1) ltac:(lia)) as Hle.
  change (2 ^ 1) with 2 in Hle. exact Hle.
Qed.

Lemma cexp_nonneg w : 0 <= cexp f w.
Proof. unfold cexp; lia. Qed.

Lemma representableb_spec w : representableb f w = true <-> representable f w.
Proof.
  unfold representableb, representable.
  rewrite andb_true_iff, Z.eqb_eq, Z.leb_le. tauto.
Qed.

Lemma representable_zero : representable f 0.
Proof.
  pose proof (prec_ge_2 f). pose proof (gmax_ge_0 f).
  unfold representable, cexp. rewrite Z.abs_0. change (Z.log2 0) with 0.
  rewrite Z.max_l by lia. change (2 ^ 0) with 1. rewrite Z.mod_1_r. lia.
Qed.

(* A value of the format at least 2^(prec-1+g) units is a multiple of 2^g. *)
Lemma representable_divides w g :
  representable f w -> 0 <= g -> 2 ^ (prec f - 1 + g) <= Z.abs w -> Z.abs w mod 2 ^ g = 0.
Proof.
  intros [Hmod _] Hg Hw. pose proof (prec_ge_2 f).
  pose proof (pow2_pos (prec f - 1 + g) ltac:(lia)) as Hp.
  assert (Hpos : 0 < Z.abs w) by lia.
  apply (Z.log2_le_pow2 _ _ Hpos) in Hw.
  assert (Hc : g <= cexp f w) by (unfold cexp; lia).
  pose proof (pow2_pos g Hg). pose proof (pow2_pos (cexp f w) (cexp_nonneg w)).
  apply Z.mod_divide; [lia|].
  apply Z.divide_trans with (2 ^ cexp f w).
  - apply pow2_divide; lia.
  - apply Z.mod_divide; [lia | exact Hmod].
Qed.

Lemma representable_bound w : representable f w -> Z.abs w <= fmax f.
Proof.
  intros [Hmod Hc]. pose proof (prec_ge_2 f). pose proof (gmax_ge_0 f).
  pose proof (pow2_pos (prec f) ltac:(lia)). pose proof (pow2_pos (gmax f) ltac:(lia)).
  unfold fmax.
  pose proof (cexp_nonneg w) as Hc0.
  set (c := cexp f w) in *.
  pose proof (pow2_pos c Hc0) as Hpc.
  destruct (Z.eq_dec w 0) as [->|Hw].
  { rewrite Z.abs_0. nia. }
  assert (Hlt : Z.abs w < 2 ^ (prec f + c)).
  { apply Z.log2_lt_pow2; [lia|]. unfold c, cexp. lia. }
  rewrite pow2_add in Hlt by lia.
  apply Z.div_exact in Hmod; [|lia].
  assert (Hk0 : 0 <= Z.abs w / 2 ^ c) by (apply Z.div_pos; lia).
  set (k := Z.abs w / 2 ^ c) in *.
  assert (k < 2 ^ prec f) by nia.
  assert (2 ^ c <= 2 ^ gmax f) by (apply pow2_le; lia).
  nia.
Qed.

Lemma representable_intro m g :
  0 <= m < 2 ^ prec f -> 0 <= g <= gmax f -> representable f (m * 2 ^ g).
Proof.
  intros Hm Hg. pose proof (prec_ge_2 f). pose proof (pow2_pos g (proj1 Hg)).
  destruct (Z.eq_dec m 0) as [->|Hm0].
  { apply representable_zero. }
  assert (Habs : Z.abs (m * 2 ^ g) = m * 2 ^ g) by (apply Z.abs_eq; nia).
  assert (Hlm : Z.log2 m < prec f) by (apply Z.log2_lt_pow2; lia).
  assert (Hc : cexp f (m * 2 ^ g) <= g).
  { unfold cexp. rewrite Habs, Z.log2_mul_pow2 by lia. lia. }
  pose proof (cexp_nonneg (m * 2 ^ g)).
  pose proof (pow2_pos (cexp f (m * 2 ^ g)) ltac:(lia)).
  split; [|lia].
  rewrite Habs. apply Z.mod_divide; [lia|].
  apply Z.divide_trans with (2 ^ g); [apply pow2_divide; lia|].
  apply Z.divide_factor_r.
Qed.

(* The significand and spacing of m * 2^g for a significand of prec bits. *)
Lemma sig_mul M G :
  0 <= G -> 0 <= M < 2 ^ prec f -> (0 < G -> 2 ^ (prec f - 1) <= M) ->
  cexp f (M * 2 ^ G) = G /\ sig f (M * 2 ^ G) = M.
Proof.
  intros HG HM HMG. pose proof (prec_ge_2 f). pose proof (pow2_pos G HG) as HL.
  pose proof pow2_prec_ge_2.
  assert (Hc : cexp f (M * 2 ^ G) = G).
  { unfold cexp. destruct (Z.eq_dec M 0) as [->|HM0].
    - rewrite Z.mul_0_l, Z.abs_0. change (Z.log2 0) with 0.
      destruct (Z.eq_dec G 0) as [->|HG0]; [lia|].
      specialize (HMG ltac:(lia)). lia.
    - rewrite Z.abs_eq by nia. rewrite Z.log2_mul_pow2 by lia.
      assert (Z.log2 M < prec f) by (apply Z.log2_lt_pow2; lia).
      destruct (Z.eq_dec G 0) as [->|HG0]; [lia|].
      assert (prec f - 1 <= Z.log2 M) by (apply Z.log2_le_pow2; [lia|]; apply HMG; lia).
      lia. }
  split; [exact Hc|]. unfold sig. rewrite Hc, Z.abs_eq by nia. apply Z.div_mul. lia.
Qed.

Lemma sig_top G :
  0 <= G -> 2 ^ prec f * 2 ^ G = 2 ^ (prec f - 1) * 2 ^ (G + 1) /\
  sig f (2 ^ prec f * 2 ^ G) = 2 ^ (prec f - 1).
Proof.
  intros HG. pose proof (prec_ge_2 f).
  assert (Heq : 2 ^ prec f * 2 ^ G = 2 ^ (prec f - 1) * 2 ^ (G + 1)).
  { rewrite pow2_prec, pow2_succ by lia. ring. }
  split; [exact Heq|]. rewrite Heq. pose proof pow2_prec_ge_2.
  refine (proj2 (sig_mul (2 ^ (prec f - 1)) (G + 1) _ _ _)); [lia | rewrite pow2_prec; lia | intros; lia].
Qed.

Lemma even_pow2_prec : Z.even (2 ^ (prec f - 1)) = true.
Proof. pose proof (prec_ge_2 f). rewrite Z.even_pow by lia. reflexivity. Qed.

Lemma quantum_nonneg N D : 0 <= quantum f N D.
Proof. unfold quantum; lia. Qed.

Lemma quantum_bounds N D :
  0 < N -> 0 < D ->
  N / (D * 2 ^ quantum f N D) < 2 ^ prec f /\
  (0 < quantum f N D -> 2 ^ (prec f - 1) <= N / (D * 2 ^ quantum f N D)).
Proof.
  intros HN HD. pose proof (prec_ge_2 f).
  pose proof (quantum_nonneg N D) as HG.
  pose proof (pow2_pos _ HG) as HL.
  unfold quantum in *.
  rewrite <- Z.div_div by lia.
  set (q := N / D) in *.
  assert (Hq : 0 <= q) by (apply Z.div_pos; lia).
  destruct (Z.eq_dec q 0) as [Hq0|Hq0].
  { rewrite Hq0 in *. change (Z.log2 0) with 0 in *. rewrite Z.max_l in * by lia.
    change (2 ^ 0) with 1 in *. rewrite Z.div_0_l by lia. split; [|lia].
    apply pow2_pos; lia. }
  pose proof (Z.log2_spec q ltac:(lia)) as [Hlo Hhi].
  pose proof (Z.log2_nonneg q).
  destruct (Z_le_gt_dec (Z.log2 q - prec f + 1) 0) as [Hs|Hs].
  - rewrite Z.max_l by lia. change (2 ^ 0) with 1. rewrite Z.div_1_r. split; [|lia].
    eapply Z.lt_le_trans; [exact Hhi|]. apply pow2_le. lia.
  - rewrite Z.max_r by lia. split.
    + apply Z.div_lt_upper_bound; [apply pow2_pos; lia|].
      rewrite <- pow2_add by lia.
      replace (Z.log2 q - prec f + 1 + prec f) with (Z.succ (Z.log2 q)) by lia. exact Hhi.
    + intros _. apply Z.div_le_lower_bound; [apply pow2_pos; lia|].
      rewrite <- pow2_add by lia.
      replace (Z.log2 q - prec f + 1 + (prec f - 1)) with (Z.log2 q) by lia. exact Hlo.
Qed.

(* N / D as Q spacings of 2^G units and a remainder R out of D * 2^G. *)
Lemma decompose N D :
  0 < N -> 0 < D ->
  exists G Q R,
    0 <= G /\ round_unbounded f N D = rne Q R (D * 2 ^ G) * 2 ^ G /\
    N = D * 2 ^ G * Q + R /\ 0 <= R < D * 2 ^ G /\ 0 <= Q < 2 ^ prec f /\
    (0 < G -> 2 ^ (prec f - 1) <= Q) /\ quantum f N D = G.
Proof.
  intros HN HD. pose proof (quantum_bounds N D HN HD) as [Hlt Hge].
  pose proof (quantum_nonneg N D) as HG. pose proof (pow2_pos _ HG) as HL.
  assert (HDL : 0 < D * 2 ^ quantum f N D) by nia.
  pose proof (Z.mod_pos_bound N _ HDL) as HR.
  pose proof (Z.div_mod N (D * 2 ^ quantum f N D) ltac:(lia)) as HNdm.
  assert (HQ0 : 0 <= N / (D * 2 ^ quantum f N D)) by (apply Z.div_pos; lia).
  exists (quantum f N D), (N / (D * 2 ^ quantum f N D)), (N mod (D * 2 ^ quantum f N D)).
  split; [exact HG|]. split; [reflexivity|]. split; [exact HNdm|]. split; [exact HR|].
  split; [lia|]. split; [exact Hge|]. reflexivity.
Qed.

Lemma rne_spec Q R DL :
  (2 * R < DL -> rne Q R DL = Q) /\ (DL < 2 * R -> rne Q R DL = Q + 1) /\
  (2 * R = DL -> rne Q R DL = if Z.even Q then Q else Q + 1).
Proof.
  unfold rne. destruct (Z.compare_spec (2 * R) DL) as [H|H|H];
    repeat split; intros; first [reflexivity | lia].
Qed.

(* No value of the format lies strictly between Q and Q + 1 spacings. *)
Lemma gap G Q w :
  0 <= G -> 0 <= Q -> (0 < G -> 2 ^ (prec f - 1) <= Q) ->
  representable f w -> Q * 2 ^ G < w -> (Q + 1) * 2 ^ G <= w.
Proof.
  intros HG HQ HQG Hw Hlt. pose proof (prec_ge_2 f). pose proof (pow2_pos G HG) as HL.
  destruct (Z.eq_dec G 0) as [->|HG0].
  { change (2 ^ 0) with 1 in *. lia. }
  specialize (HQG ltac:(lia)).
  assert (Hwpos : 0 < w) by nia.
  assert (Hdiv : Z.abs w mod 2 ^ G = 0).
  { apply (representable_divides w G Hw HG). rewrite pow2_add by lia. nia. }
  rewrite Z.abs_eq in Hdiv by lia.
  apply Z.div_exact in Hdiv; [|lia].
  set (k := w / 2 ^ G) in *.
  assert (Q < k) by nia.
  nia.
Qed.

Lemma side G Q w :
  0 <= G -> 0 <= Q -> (0 < G -> 2 ^ (prec f - 1) <= Q) ->
  representable f w -> w <= Q * 2 ^ G \/ (Q + 1) * 2 ^ G <= w.
Proof.
  intros. destruct (Z_le_gt_dec w (Q * 2 ^ G)); [left; lia | right; apply (gap G Q w); auto; lia].
Qed.

Theorem round_unbounded_nearest N D w' :
  0 < N -> 0 < D -> representable f w' ->
  Z.abs (N - round_unbounded f N D * D) <= Z.abs (N - w' * D).
Proof.
  intros HN HD Hw'.
  destruct (decompose N D HN HD) as (G & Q & R & HG & Hround & HNdm & HR & HQ & HQG & _).
  rewrite Hround. pose proof (pow2_pos G HG) as HL.
  pose proof (side G Q w' HG (proj1 HQ) HQG Hw') as Hside.
  set (L := 2 ^ G) in *.
  destruct (rne_spec Q R (D * L)) as (Hlt & Hgt & Heq).
  assert (Hlo : w' <= Q * L -> w' * D <= Q * L * D)
    by (intros; apply Z.mul_le_mono_nonneg_r; lia).
  assert (Hhi : (Q + 1) * L <= w' -> (Q + 1) * L * D <= w' * D)
    by (intros; apply Z.mul_le_mono_nonneg_r; lia).
  destruct (Z.lt_trichotomy (2 * R) (D * L)) as [C|[C|C]].
  - rewrite (Hlt C). destruct Hside as [S|S]; [specialize (Hlo S) | specialize (Hhi S)]; lia.
  - rewrite (Heq C). destruct (Z.even Q);
      destruct Hside as [S|S]; [specialize (Hlo S) | specialize (Hhi S) | specialize (Hlo S) | specialize (Hhi S)];
      lia.
  - rewrite (Hgt C). destruct Hside as [S|S]; [specialize (Hlo S) | specialize (Hhi S)]; lia.
Qed.

(* Of Q and Q + 1 spacings, the significands are never both even. *)
Lemma parity G Q :
  0 <= G -> 0 <= Q < 2 ^ prec f -> (0 < G -> 2 ^ (prec f - 1) <= Q) ->
  Z.even (sig f (Q * 2 ^ G)) = true -> Z.even (sig f ((Q + 1) * 2 ^ G)) = true -> False.
Proof.
  intros HG HQ HQG Hlo Hhi. pose proof (prec_ge_2 f). pose proof pow2_prec_ge_2.
  rewrite (proj2 (sig_mul Q G HG HQ HQG)) in Hlo.
  destruct (Z.eq_dec (Q + 1) (2 ^ prec f)) as [Htop|Htop].
  - assert (Q = 2 * 2 ^ (prec f - 1) - 1) by (rewrite pow2_prec in Htop; lia).
    subst Q. rewrite Z.even_sub, Z.even_mul in Hlo. cbn in Hlo. discriminate Hlo.
  - rewrite (proj2 (sig_mul (Q + 1) G HG ltac:(lia) ltac:(intros; specialize (HQG ltac:(lia)); lia))) in Hhi.
    rewrite Z.even_add in Hhi. rewrite Hlo in Hhi. cbn in Hhi. discriminate Hhi.
Qed.

Lemma round_unbounded_ties N D w' :
  0 < N -> 0 < D -> representable f w' -> w' <> round_unbounded f N D ->
  Z.abs (N - round_unbounded f N D * D) = Z.abs (N - w' * D) ->
  Z.even (sig f (round_unbounded f N D)) = true.
Proof.
  intros HN HD Hw' Hne Hdist.
  destruct (decompose N D HN HD) as (G & Q & R & HG & Hround & HNdm & HR & HQ & HQG & _).
  rewrite Hround in *. pose proof (pow2_pos G HG) as HL.
  pose proof (side G Q w' HG (proj1 HQ) HQG Hw') as Hside.
  pose proof (prec_ge_2 f). pose proof pow2_prec_ge_2.
  destruct (rne_spec Q R (D * 2 ^ G)) as (Hlt & Hgt & Heq).
  assert (Hlo : w' < Q * 2 ^ G -> w' * D < Q * 2 ^ G * D)
    by (intros; apply Z.mul_lt_mono_pos_r; lia).
  assert (Hhi : (Q + 1) * 2 ^ G < w' -> (Q + 1) * 2 ^ G * D < w' * D)
    by (intros; apply Z.mul_lt_mono_pos_r; lia).
  assert (Hlo' : w' <= Q * 2 ^ G -> w' * D <= Q * 2 ^ G * D)
    by (intros; apply Z.mul_le_mono_nonneg_r; lia).
  assert (Hhi' : (Q + 1) * 2 ^ G <= w' -> (Q + 1) * 2 ^ G * D <= w' * D)
    by (intros; apply Z.mul_le_mono_nonneg_r; lia).
  destruct (Z.lt_trichotomy (2 * R) (D * 2 ^ G)) as [C|[C|C]].
  - exfalso. rewrite (Hlt C) in *.
    destruct Hside as [S|S].
    + assert (w' < Q * 2 ^ G) by lia. specialize (Hlo ltac:(lia)). lia.
    + specialize (Hhi' S). lia.
  - rewrite (Heq C) in *. destruct (Z.even Q) eqn:E.
    + rewrite (proj2 (sig_mul Q G HG HQ HQG)). exact E.
    + destruct (Z.eq_dec (Q + 1) (2 ^ prec f)) as [Htop|Htop].
      * rewrite Htop, (proj2 (sig_top G HG)). apply even_pow2_prec.
      * rewrite (proj2 (sig_mul (Q + 1) G HG ltac:(lia) ltac:(intros; specialize (HQG ltac:(lia)); lia))).
        rewrite Z.even_add, E. reflexivity.
  - exfalso. rewrite (Hgt C) in *.
    destruct Hside as [S|S].
    + specialize (Hlo' S). lia.
    + assert ((Q + 1) * 2 ^ G < w') by lia. specialize (Hhi ltac:(lia)). lia.
Qed.

Lemma round_unbounded_nonneg N D : 0 < N -> 0 < D -> 0 <= round_unbounded f N D.
Proof.
  intros HN HD.
  destruct (decompose N D HN HD) as (G & Q & R & HG & Hround & _ & _ & HQ & _ & _).
  rewrite Hround. pose proof (pow2_pos G HG).
  destruct (rne_spec Q R (D * 2 ^ G)) as (Hlt & Hgt & Heq).
  destruct (Z.lt_trichotomy (2 * R) (D * 2 ^ G)) as [C|[C|C]].
  - rewrite (Hlt C). nia.
  - rewrite (Heq C). destruct (Z.even Q); nia.
  - rewrite (Hgt C). nia.
Qed.

Lemma round_unbounded_representable N D :
  0 < N -> 0 < D -> round_unbounded f N D <= fmax f -> representable f (round_unbounded f N D).
Proof.
  intros HN HD Hmax.
  destruct (decompose N D HN HD) as (G & Q & R & HG & Hround & _ & _ & HQ & HQG & _).
  rewrite Hround in *. pose proof (pow2_pos G HG) as HL.
  pose proof (prec_ge_2 f). pose proof pow2_prec_ge_2. pose proof (gmax_ge_0 f).
  pose proof (pow2_pos (gmax f) (gmax_ge_0 f)) as HLm.
  unfold fmax in Hmax. rewrite pow2_prec in *.
  set (P := 2 ^ (prec f - 1)) in *.
  assert (HM : rne Q R (D * 2 ^ G) = Q \/ rne Q R (D * 2 ^ G) = Q + 1).
  { destruct (rne_spec Q R (D * 2 ^ G)) as (Hlt & Hgt & Heq).
    destruct (Z.lt_trichotomy (2 * R) (D * 2 ^ G)) as [C|[C|C]].
    - left; apply Hlt, C.
    - rewrite (Heq C). destruct (Z.even Q); auto.
    - right; apply Hgt, C. }
  set (M := rne Q R (D * 2 ^ G)) in *.
  (* A spacing coarser than the largest binade's puts the value past fmax. *)
  assert (HMQ : Q <= M) by lia.
  assert (Hbig : gmax f < G -> False).
  { intros Hg. specialize (HQG ltac:(lia)).
    assert (H2 : 2 * 2 ^ gmax f <= 2 ^ G) by (rewrite <- pow2_succ by lia; apply pow2_le; lia).
    assert (P * 2 ^ G <= M * 2 ^ G) by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (P * (2 * 2 ^ gmax f) <= P * 2 ^ G) by (apply Z.mul_le_mono_nonneg_l; lia).
    lia. }
  destruct (Z.eq_dec M (2 * P)) as [Htop|Htop].
  - rewrite Htop in Hmax.
    assert (G < gmax f).
    { destruct (Z_lt_ge_dec G (gmax f)) as [|Hge]; [assumption|].
      destruct (Z.eq_dec G (gmax f)) as [->|]; [lia | exfalso; apply Hbig; lia]. }
    rewrite Htop. replace (2 * P * 2 ^ G) with (P * 2 ^ (G + 1)) by (rewrite pow2_succ by lia; ring).
    apply representable_intro; [rewrite pow2_prec; fold P; lia | lia].
  - apply representable_intro; [rewrite pow2_prec; fold P; lia|].
    split; [exact HG|]. destruct (Z_le_gt_dec G (gmax f)); [assumption | exfalso; apply Hbig; lia].
Qed.

Lemma round_pos_eq N D :
  round_pos f N D = if fmax f <? round_unbounded f N D then None else Some (round_unbounded f N D).
Proof. reflexivity. Qed.

Lemma round_pos_some N D w :
  round_pos f N D = Some w -> w = round_unbounded f N D /\ round_unbounded f N D <= fmax f.
Proof.
  rewrite round_pos_eq. destruct (Z.ltb_spec (fmax f) (round_unbounded f N D)) as [Hc|Hc];
    intros H; [discriminate|]. injection H as <-. split; [reflexivity | exact Hc].
Qed.

Lemma round_pos_none_raw N D : round_pos f N D = None <-> fmax f < round_unbounded f N D.
Proof.
  rewrite round_pos_eq. destruct (Z.ltb_spec (fmax f) (round_unbounded f N D));
    split; intros; first [discriminate | reflexivity | lia].
Qed.

Theorem round_pos_none N D :
  0 < N -> 0 < D -> (round_pos f N D = None <-> threshold f * D <= 2 * N).
Proof.
  intros HN HD. rewrite round_pos_none_raw.
  destruct (decompose N D HN HD) as (G & Q & R & HG & Hround & HNdm & HR & HQ & HQG & _).
  rewrite Hround. pose proof (pow2_pos G HG) as HL.
  pose proof (prec_ge_2 f). pose proof pow2_prec_ge_2. pose proof (gmax_ge_0 f).
  pose proof (pow2_pos (gmax f) (gmax_ge_0 f)) as HLm.
  unfold threshold, fmax. rewrite pow2_prec in *.
  set (P := 2 ^ (prec f - 1)) in *.
  destruct (rne_spec Q R (D * 2 ^ G)) as (Hlt & Hgt & Heq).
  assert (HM : (2 * R < D * 2 ^ G /\ rne Q R (D * 2 ^ G) = Q) \/
               (D * 2 ^ G <= 2 * R /\ (rne Q R (D * 2 ^ G) = Q + 1 \/
                                      (rne Q R (D * 2 ^ G) = Q /\ Z.even Q = true)))).
  { destruct (Z.lt_trichotomy (2 * R) (D * 2 ^ G)) as [C|[C|C]].
    - left; split; [exact C | apply Hlt, C].
    - right; split; [lia|]. rewrite (Heq C). destruct (Z.even Q) eqn:E; [right; auto | left; auto].
    - right; split; [lia|]. left; apply Hgt, C. }
  set (M := rne Q R (D * 2 ^ G)) in *.
  assert (HMQ : Q <= M <= Q + 1) by (destruct HM as [[_ E]|[_ [E|[E _]]]]; lia).
  assert (Hodd : Z.even (2 * P - 1) = false) by (rewrite Z.even_sub, Z.even_mul; reflexivity).
  assert (HDLm : 0 < D * 2 ^ gmax f) by nia.
  assert (HPLm : D * 2 ^ gmax f <= P * (D * 2 ^ gmax f)) by nia.
  destruct (Z.lt_trichotomy G (gmax f)) as [Hg|[Hg|Hg]].
  - assert (H2L : 2 * 2 ^ G <= 2 ^ gmax f) by (rewrite <- pow2_succ by lia; apply pow2_le; lia).
    set (L := 2 ^ G) in *. set (Lm := 2 ^ gmax f) in *.
    assert (HML : M * L <= 2 * P * L) by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (HPL : L <= P * L) by nia.
    assert (HLL : (2 * P - 1) * (2 * L) <= (2 * P - 1) * Lm) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (HNup : N < D * L * (Q + 1)) by lia.
    assert (HQ1 : D * L * (Q + 1) <= D * L * (2 * P)) by (apply Z.mul_le_mono_nonneg_l; nia).
    assert (HDL : D * (2 * L) * P <= D * Lm * P) by (apply Z.mul_le_mono_nonneg_r; [lia | nia]).
    split; intros; lia.
  - subst G. set (Lm := 2 ^ gmax f) in *.
    split.
    + intros Hc.
      assert (HM2 : 2 * P - 1 < M).
      { destruct (Z_le_gt_dec M (2 * P - 1)) as [Hle|]; [|lia].
        assert (M * Lm <= (2 * P - 1) * Lm) by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
      assert (HQtop : Q = 2 * P - 1) by lia. subst Q.
      destruct HM as [[_ E]|[HR2 _]]; [lia|]. lia.
    + intros Ht.
      assert (HQtop : Q = 2 * P - 1).
      { destruct (Z.eq_dec Q (2 * P - 1)) as [|Hne]; [assumption|].
        assert (D * Lm * Q <= D * Lm * (2 * P - 2)) by (apply Z.mul_le_mono_nonneg_l; lia). lia. }
      subst Q.
      assert (HR2 : D * Lm <= 2 * R) by lia.
      assert (HM1 : M = 2 * P - 1 + 1).
      { destruct HM as [[C _]|[_ [E|[_ E]]]]; [lia | exact E | rewrite Hodd in E; discriminate]. }
      rewrite HM1. lia.
  - specialize (HQG ltac:(lia)).
    assert (H2L : 2 * 2 ^ gmax f <= 2 ^ G) by (rewrite <- pow2_succ by lia; apply pow2_le; lia).
    set (L := 2 ^ G) in *. set (Lm := 2 ^ gmax f) in *.
    assert (HQP : D * L * P <= D * L * Q) by (apply Z.mul_le_mono_nonneg_l; nia).
    assert (HLP : D * (2 * Lm) * P <= D * L * P) by (apply Z.mul_le_mono_nonneg_r; [lia | nia]).
    assert (HMP : P * L <= M * L) by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (HPL : P * (2 * Lm) <= P * L) by (apply Z.mul_le_mono_nonneg_l; lia).
    split; intros; lia.
Qed.

Theorem round_pos_correct N D w :
  0 < N -> 0 < D -> round_pos f N D = Some w ->
  0 <= w /\ nearest f N D w /\ ties_even f N D w.
Proof.
  intros HN HD Hw. apply round_pos_some in Hw as [-> Hc].
  split; [apply round_unbounded_nonneg; auto|].
  split; [split|].
  - apply round_unbounded_representable; auto.
  - intros w' Hw'. apply round_unbounded_nearest; auto.
  - intros w' Hw' Hne Hd. apply (round_unbounded_ties N D w'); auto.
Qed.

(* Correct rounding is a function of N / D: any value of the format that is
   nearest and ties to even is the one round_pos computes. *)
Theorem round_pos_unique N D w w' :
  0 < N -> 0 < D -> round_pos f N D = Some w ->
  nearest f N D w' -> ties_even f N D w' -> w' = w.
Proof.
  intros HN HD Hw [Hrep' Hnear'] Hties'.
  pose proof (round_pos_correct N D w HN HD Hw) as (_ & [Hrep Hnear] & Hties).
  apply round_pos_some in Hw as [-> Hc].
  destruct (decompose N D HN HD) as (G & Q & R & HG & Hround & HNdm & HR & HQ & HQG & _).
  pose proof (pow2_pos G HG) as HL.
  specialize (Hnear' _ Hrep). specialize (Hnear w' Hrep').
  assert (Hd : Z.abs (N - w' * D) = Z.abs (N - round_unbounded f N D * D)) by lia.
  (* The nearest values lie at Q or Q + 1 spacings. *)
  assert (Hmin : Z.abs (N - round_unbounded f N D * D) <= R /\
                 Z.abs (N - round_unbounded f N D * D) <= D * 2 ^ G - R).
  { rewrite Hround. destruct (rne_spec Q R (D * 2 ^ G)) as (Hlt & Hgt & Heq).
    destruct (Z.lt_trichotomy (2 * R) (D * 2 ^ G)) as [C|[C|C]].
    - rewrite (Hlt C). lia.
    - rewrite (Heq C). destruct (Z.even Q); lia.
    - rewrite (Hgt C). lia. }
  assert (Hw'c : w' = Q * 2 ^ G \/ w' = (Q + 1) * 2 ^ G).
  { destruct (side G Q w' HG (proj1 HQ) HQG Hrep') as [S|S].
    - left. destruct (Z.eq_dec w' (Q * 2 ^ G)) as [|Hne]; [assumption|].
      assert (w' * D < Q * 2 ^ G * D) by (apply Z.mul_lt_mono_pos_r; lia). lia.
    - right. destruct (Z.eq_dec w' ((Q + 1) * 2 ^ G)) as [|Hne]; [assumption|].
      assert ((Q + 1) * 2 ^ G * D < w' * D) by (apply Z.mul_lt_mono_pos_r; lia). lia. }
  assert (Hrc : round_unbounded f N D = Q * 2 ^ G \/ round_unbounded f N D = (Q + 1) * 2 ^ G).
  { rewrite Hround. destruct (rne_spec Q R (D * 2 ^ G)) as (Hlt & Hgt & Heq).
    destruct (Z.lt_trichotomy (2 * R) (D * 2 ^ G)) as [C|[C|C]].
    - rewrite (Hlt C). auto.
    - rewrite (Heq C). destruct (Z.even Q); auto.
    - rewrite (Hgt C). auto. }
  destruct (Z.eq_dec w' (round_unbounded f N D)) as [|Hne]; [assumption|].
  exfalso.
  assert (He' : Z.even (sig f w') = true) by (apply (Hties' _ Hrep); [congruence | lia]).
  assert (He : Z.even (sig f (round_unbounded f N D)) = true)
    by (apply (Hties w' Hrep'); [exact Hne | lia]).
  destruct Hw'c as [E'|E']; destruct Hrc as [E|E]; rewrite E in He, Hne; rewrite E' in He', Hne;
    try congruence.
  - apply (parity G Q HG HQ HQG He' He).
  - apply (parity G Q HG HQ HQG He He').
Qed.

Lemma compare_mul_r a b k : 0 < k -> Z.compare (a * k) (b * k) = Z.compare a b.
Proof.
  intros Hk. destruct (Z.compare_spec a b) as [->|H|H].
  - apply Z.compare_refl.
  - apply Z.compare_lt_iff. nia.
  - apply Z.compare_gt_iff. nia.
Qed.

Lemma round_unbounded_scale N D k :
  0 < N -> 0 < D -> 0 < k -> round_unbounded f (N * k) (D * k) = round_unbounded f N D.
Proof.
  intros HN HD Hk. unfold round_unbounded, quantum. cbv zeta.
  rewrite (Z.div_mul_cancel_r N D k) by lia.
  set (L := 2 ^ Z.max 0 (Z.log2 (N / D) - prec f + 1)).
  assert (HL : 0 < L) by (apply pow2_pos; lia).
  replace (D * k * L) with (D * L * k) by ring.
  rewrite (Z.div_mul_cancel_r N (D * L) k) by nia.
  rewrite (Z.mul_mod_distr_r N (D * L) k) by nia.
  unfold rne. replace (2 * (N mod (D * L) * k)) with (2 * (N mod (D * L)) * k) by ring.
  rewrite compare_mul_r by lia. reflexivity.
Qed.

Lemma round_pos_scale N D k :
  0 < N -> 0 < D -> 0 < k -> round_pos f (N * k) (D * k) = round_pos f N D.
Proof. intros. unfold round_pos. rewrite round_unbounded_scale by auto. reflexivity. Qed.

Lemma round_pos_monotone_same N1 N2 D :
  0 < N1 -> N1 <= N2 -> 0 < D ->
  match round_pos f N1 D, round_pos f N2 D with
  | Some w1, Some w2 => w1 <= w2
  | None, Some _ => False
  | _, _ => True
  end.
Proof.
  intros HN1 HN12 HD. assert (HN2 : 0 < N2) by lia.
  destruct (round_pos f N1 D) as [w1|] eqn:E1; destruct (round_pos f N2 D) as [w2|] eqn:E2; auto.
  - destruct (Z_le_gt_dec w1 w2) as [|Hgt]; [assumption|]. exfalso.
    pose proof (round_pos_correct N1 D w1 HN1 HD E1) as (_ & [Hr1 Hn1] & _).
    pose proof (round_pos_correct N2 D w2 HN2 HD E2) as (_ & [Hr2 Hn2] & _).
    specialize (Hn1 w2 Hr2). specialize (Hn2 w1 Hr1).
    assert (w2 * D < w1 * D) by (apply Z.mul_lt_mono_pos_r; lia).
    assert (N1 = N2) by lia. subst N2. rewrite E1 in E2. injection E2 as ->. lia.
  - apply (proj1 (round_pos_none N1 D HN1 HD)) in E1.
    assert (round_pos f N2 D = None) by (apply round_pos_none; lia). congruence.
Qed.

(* Rounding is monotone: N1 / D1 <= N2 / D2 never rounds the other way, and
   once the smaller overflows so does the larger. *)
Theorem round_pos_monotone N1 D1 N2 D2 :
  0 < N1 -> 0 < D1 -> 0 < D2 -> N1 * D2 <= N2 * D1 ->
  match round_pos f N1 D1, round_pos f N2 D2 with
  | Some w1, Some w2 => w1 <= w2
  | None, Some _ => False
  | _, _ => True
  end.
Proof.
  intros HN1 HD1 HD2 Hle.
  rewrite <- (round_pos_scale N1 D1 D2) by auto.
  assert (HN2 : 0 < N2) by nia.
  rewrite <- (round_pos_scale N2 D2 D1) by auto.
  rewrite (Z.mul_comm D2 D1).
  apply round_pos_monotone_same; nia.
Qed.

(* A value of the format rounds to itself, whatever D it is scaled by. *)
Theorem round_pos_exact w D :
  0 < w -> 0 < D -> representable f w -> round_pos f (w * D) D = Some w.
Proof.
  intros Hw HD Hrep. pose proof (representable_bound w Hrep) as Hb.
  pose proof (pow2_pos (gmax f) (gmax_ge_0 f)).
  assert (HN : 0 < w * D) by nia.
  destruct (round_pos f (w * D) D) as [r|] eqn:E.
  - pose proof (round_pos_correct (w * D) D r HN HD E) as (_ & [_ Hn] & _).
    specialize (Hn w Hrep).
    replace (w * D - w * D) with 0 in Hn by ring.
    assert (r * D = w * D) by lia.
    f_equal. apply (Z.mul_reg_r _ _ D); lia.
  - apply (proj1 (round_pos_none (w * D) D HN HD)) in E.
    unfold threshold in E. rewrite Z.abs_eq in Hb by lia. nia.
Qed.

End Rounding.
