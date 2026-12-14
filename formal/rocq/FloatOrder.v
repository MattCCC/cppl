(* Classification, order and monotonicity of the IEEE 754 model (FloatOps.v):
   the theorems rows 23 to 50 of the float lemma table transcribe
   (FloatFacts.v, RFC 0030). Each holds of every format and of every value
   that meets its premises, the zeros, the infinities and NaN included, and
   is proven over Z alone. Monotonicity is that of rounding (round_monotone) applied to
   the exact quotients the operations round. *)

From Stdlib Require Import ZArith Lia Bool.
From CppL Require Import FloatRound FloatOps.
Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* Classification.                                                           *)

Theorem finite_not_nan x : is_finite x = true -> is_nan x = false.
Proof. destruct x; cbn; congruence. Qed.

Theorem finite_not_inf x : is_finite x = true -> is_inf x = false.
Proof. destruct x; cbn; congruence. Qed.

Theorem not_nan_inf_finite x : is_nan x = false -> is_inf x = false -> is_finite x = true.
Proof. destruct x; cbn; congruence. Qed.

(* A value between two finite values is finite: NaN is below and above
   nothing, and an infinity is beyond every finite value. *)
Theorem finite_between a b x :
  is_finite a = true -> is_finite b = true -> fle a x = true -> fle x b = true -> is_finite x = true.
Proof.
  intros Ha Hb H1 H2. unfold fle in H1, H2.
  destruct a as [sa|sa| |wa], b as [sb|sb| |wb]; try discriminate;
    destruct x as [s|[|]| |w]; cbn [fcompare units is_finite] in *; congruence.
Qed.

(* ------------------------------------------------------------------------ *)
(* Negation.                                                                 *)

Theorem fneg_is_nan x : is_nan (fneg x) = is_nan x.
Proof. destruct x; reflexivity. Qed.

Theorem fneg_is_inf x : is_inf (fneg x) = is_inf x.
Proof. destruct x; reflexivity. Qed.

Theorem fneg_is_finite x : is_finite (fneg x) = is_finite x.
Proof. destruct x; reflexivity. Qed.

Lemma compare_negated a b c d : c = - b -> d = - a -> (c ?= d) = (a ?= b).
Proof. intros -> ->. apply Z.compare_opp. Qed.

(* Negation reverses the order: -y compares with -x as x with y. *)
Lemma fcompare_fneg x y : fcompare (fneg y) (fneg x) = fcompare x y.
Proof.
  destruct x as [s|[|]| |w], y as [t|[|]| |v]; cbn [fneg fcompare units Bool.eqb negb];
    try reflexivity; f_equal; apply compare_negated; lia.
Qed.

Theorem fneg_antitone x y : fle x y = true -> fle (fneg y) (fneg x) = true.
Proof. unfold fle. rewrite fcompare_fneg. exact (fun H => H). Qed.

(* ------------------------------------------------------------------------ *)
(* Order.                                                                    *)

Lemma fcompare_antisym x y : fcompare y x = option_map CompOpp (fcompare x y).
Proof.
  destruct x as [s|[|]| |w], y as [t|[|]| |v]; cbn [fcompare units Bool.eqb option_map CompOpp];
    try reflexivity; f_equal; apply Z.compare_antisym.
Qed.

Theorem flt_feq x y : flt x y = true -> feq x y = false.
Proof. unfold flt, feq. destruct (fcompare x y) as [[| |]|]; congruence. Qed.

Theorem flt_feq_sym x y : flt x y = true -> feq y x = false.
Proof.
  unfold flt, feq. rewrite (fcompare_antisym x y). destruct (fcompare x y) as [[| |]|]; cbn; congruence.
Qed.

Theorem flt_fle x y : flt x y = true -> fle x y = true.
Proof. unfold flt, fle. destruct (fcompare x y) as [[| |]|]; congruence. Qed.

Ltac order_cases :=
  unfold fle, flt;
  match goal with |- forall x y z, _ =>
    intros x y z; destruct x as [s|[|]| |w], y as [t|[|]| |v], z as [u|[|]| |r]
  end;
  cbn [fcompare units Bool.eqb]; intros H1 H2; try discriminate; try reflexivity;
  rewrite ?lt_match, ?le_match in *; rewrite ?Z.ltb_lt, ?Z.leb_le in *;
  first [lia | apply Z.ltb_lt; lia | apply Z.leb_le; lia].

Theorem fle_trans : forall x y z, fle x y = true -> fle y z = true -> fle x z = true.
Proof. order_cases. Qed.

Theorem fle_flt_trans : forall x y z, fle x y = true -> flt y z = true -> flt x z = true.
Proof. order_cases. Qed.

Theorem flt_fle_trans : forall x y z, flt x y = true -> fle y z = true -> flt x z = true.
Proof. order_cases. Qed.

(* ------------------------------------------------------------------------ *)
(* The sign of a finite value against zero.                                  *)

Lemma fle_zero_units z : is_finite z = true -> fle (FZero false) z = true -> 0 <= units z.
Proof.
  intros Hz Hle. rewrite (finite_fle (FZero false) z eq_refl Hz) in Hle. apply Z.leb_le in Hle. exact Hle.
Qed.

Lemma fle_units_zero z : is_finite z = true -> fle z (FZero false) = true -> units z <= 0.
Proof.
  intros Hz Hle. rewrite (finite_fle z (FZero false) Hz eq_refl) in Hle. apply Z.leb_le in Hle. exact Hle.
Qed.

Lemma flt_zero_pos z : is_finite z = true -> flt (FZero false) z = true -> exists w, z = FFin w /\ 0 < w.
Proof.
  destruct z as [s|s| |w]; intros Hz Hlt; try discriminate; unfold flt in Hlt; cbn [fcompare units] in Hlt;
    rewrite lt_match, Z.ltb_lt in Hlt; try lia. exists w. split; [reflexivity | exact Hlt].
Qed.

Lemma flt_neg_zero z : is_finite z = true -> flt z (FZero false) = true -> exists w, z = FFin w /\ w < 0.
Proof.
  destruct z as [s|s| |w]; intros Hz Hlt; try discriminate; unfold flt in Hlt; cbn [fcompare units] in Hlt;
    rewrite lt_match, Z.ltb_lt in Hlt; try lia. exists w. split; [reflexivity | exact Hlt].
Qed.

(* A finite value at least a positive one is a positive nonzero value, and one
   at most a negative one a negative nonzero value. *)
Lemma fle_pos y w : is_finite y = true -> 0 < w -> fle (FFin w) y = true -> exists v, y = FFin v /\ w <= v.
Proof.
  intros Hy Hw Hle. rewrite (finite_fle (FFin w) y eq_refl Hy) in Hle. apply Z.leb_le in Hle.
  destruct y as [s|s| |v]; try discriminate; cbn [units] in Hle; try lia. exists v. split; [reflexivity | exact Hle].
Qed.

Lemma fle_neg x w : is_finite x = true -> w < 0 -> fle x (FFin w) = true -> exists v, x = FFin v /\ v <= w.
Proof.
  intros Hx Hw Hle. rewrite (finite_fle x (FFin w) Hx eq_refl) in Hle. apply Z.leb_le in Hle.
  destruct x as [s|s| |v]; try discriminate; cbn [units] in Hle; try lia. exists v. split; [reflexivity | exact Hle].
Qed.

(* ------------------------------------------------------------------------ *)
(* Monotonicity of the operations, on finite operands.                       *)

Section Monotone.

Variable f : format.

Theorem fsub_fadd x y : fsub f x y = fadd f x (fneg y).
Proof. reflexivity. Qed.

Theorem fadd_monotone_r x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  fle x y = true -> fle (fadd f z x) (fadd f z y) = true.
Proof.
  intros Hx Hy Hz Hle. rewrite (fadd_comm f z x), (fadd_comm f z y). apply fadd_monotone; assumption.
Qed.

Theorem fsub_monotone_l x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  fle x y = true -> fle (fsub f x z) (fsub f y z) = true.
Proof.
  intros Hx Hy Hz Hle. unfold fsub. apply fadd_monotone; try assumption. rewrite fneg_is_finite. exact Hz.
Qed.

Theorem fsub_antitone_r x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  fle x y = true -> fle (fsub f z y) (fsub f z x) = true.
Proof.
  intros Hx Hy Hz Hle. unfold fsub. apply fadd_monotone_r; try rewrite fneg_is_finite; try assumption.
  apply fneg_antitone. exact Hle.
Qed.

Theorem fmul_monotone_r x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  fle (FZero false) z = true -> fle x y = true -> fle (fmul f z x) (fmul f z y) = true.
Proof.
  intros Hx Hy Hz H0 Hle. rewrite (fmul_comm f z x), (fmul_comm f z y).
  apply fmul_monotone; try assumption. apply fle_zero_units; assumption.
Qed.

Theorem fmul_antitone_l x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  fle z (FZero false) = true -> fle x y = true -> fle (fmul f y z) (fmul f x z) = true.
Proof.
  intros Hx Hy Hz H0 Hle. pose proof (pow2_emin_pos f) as Hu. pose proof (fle_units_zero z Hz H0) as Hz0.
  rewrite (finite_fle x y Hx Hy) in Hle. apply Z.leb_le in Hle.
  unfold fmul. rewrite (finite_mul_outcome f y z Hy Hz), (finite_mul_outcome f x z Hx Hz).
  cbn [eval]. apply round_monotone; [lia | lia |].
  assert (units y * units z <= units x * units z) by nia. nia.
Qed.

Theorem fmul_antitone_r x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  fle z (FZero false) = true -> fle x y = true -> fle (fmul f z y) (fmul f z x) = true.
Proof.
  intros Hx Hy Hz H0 Hle. rewrite (fmul_comm f z y), (fmul_comm f z x). apply fmul_antitone_l; assumption.
Qed.

Lemma finite_div_outcome x w :
  is_finite x = true ->
  div_outcome f x (FFin w) = Rounded (xorb (signbit x) (w <? 0)) (units x * 2 ^ (- emin f) * Z.sgn w) (Z.abs w).
Proof. intros Hx. destruct x; try discriminate; reflexivity. Qed.

Theorem fdiv_monotone_l x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  flt (FZero false) z = true -> fle x y = true -> fle (fdiv f x z) (fdiv f y z) = true.
Proof.
  intros Hx Hy Hz H0 Hle. pose proof (pow2_emin_pos f) as Hu.
  destruct (flt_zero_pos z Hz H0) as [w [-> Hw]].
  rewrite (finite_fle x y Hx Hy) in Hle. apply Z.leb_le in Hle.
  unfold fdiv. rewrite (finite_div_outcome x w Hx), (finite_div_outcome y w Hy). cbn [eval].
  rewrite Z.sgn_pos, Z.abs_eq by lia. apply round_monotone; [lia | lia |]. assert (0 < 2 ^ (- emin f) * w) by nia. nia.
Qed.

Theorem fdiv_antitone_l x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  flt z (FZero false) = true -> fle x y = true -> fle (fdiv f y z) (fdiv f x z) = true.
Proof.
  intros Hx Hy Hz H0 Hle. pose proof (pow2_emin_pos f) as Hu.
  destruct (flt_neg_zero z Hz H0) as [w [-> Hw]].
  rewrite (finite_fle x y Hx Hy) in Hle. apply Z.leb_le in Hle.
  unfold fdiv. rewrite (finite_div_outcome y w Hy), (finite_div_outcome x w Hx). cbn [eval].
  rewrite Z.sgn_neg, Z.abs_neq by lia. apply round_monotone; [lia | lia |]. assert (0 < 2 ^ (- emin f) * (- w)) by nia. nia.
Qed.

Theorem fdiv_antitone_r x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  fle (FZero false) z = true -> flt (FZero false) x = true -> fle x y = true ->
  fle (fdiv f z y) (fdiv f z x) = true.
Proof.
  intros Hx Hy Hz H0 Hp Hle. pose proof (pow2_emin_pos f) as Hu. pose proof (fle_zero_units z Hz H0) as Hz0.
  destruct (flt_zero_pos x Hx Hp) as [a [-> Ha]]. destruct (fle_pos y a Hy Ha Hle) as [b [-> Hb]].
  unfold fdiv. rewrite !(finite_div_outcome z) by exact Hz. cbn [eval].
  rewrite !Z.sgn_pos, !Z.abs_eq by lia. apply round_monotone; [lia | lia |]. assert (0 <= units z * 2 ^ (- emin f)) by nia. nia.
Qed.

Theorem fdiv_monotone_r x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  fle z (FZero false) = true -> flt (FZero false) x = true -> fle x y = true ->
  fle (fdiv f z x) (fdiv f z y) = true.
Proof.
  intros Hx Hy Hz H0 Hp Hle. pose proof (pow2_emin_pos f) as Hu. pose proof (fle_units_zero z Hz H0) as Hz0.
  destruct (flt_zero_pos x Hx Hp) as [a [-> Ha]]. destruct (fle_pos y a Hy Ha Hle) as [b [-> Hb]].
  unfold fdiv. rewrite !(finite_div_outcome z) by exact Hz. cbn [eval].
  rewrite !Z.sgn_pos, !Z.abs_eq by lia. apply round_monotone; [lia | lia |]. assert (units z * 2 ^ (- emin f) <= 0) by nia. nia.
Qed.

Theorem fdiv_antitone_r_neg x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  fle (FZero false) z = true -> flt y (FZero false) = true -> fle x y = true ->
  fle (fdiv f z y) (fdiv f z x) = true.
Proof.
  intros Hx Hy Hz H0 Hn Hle. pose proof (pow2_emin_pos f) as Hu. pose proof (fle_zero_units z Hz H0) as Hz0.
  destruct (flt_neg_zero y Hy Hn) as [b [-> Hb]]. destruct (fle_neg x b Hx Hb Hle) as [a [-> Ha]].
  unfold fdiv. rewrite !(finite_div_outcome z) by exact Hz. cbn [eval].
  rewrite !Z.sgn_neg, !Z.abs_neq by lia. apply round_monotone; [lia | lia |]. assert (0 <= units z * 2 ^ (- emin f)) by nia. nia.
Qed.

Theorem fdiv_monotone_r_neg x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  fle z (FZero false) = true -> flt y (FZero false) = true -> fle x y = true ->
  fle (fdiv f z x) (fdiv f z y) = true.
Proof.
  intros Hx Hy Hz H0 Hn Hle. pose proof (pow2_emin_pos f) as Hu. pose proof (fle_units_zero z Hz H0) as Hz0.
  destruct (flt_neg_zero y Hy Hn) as [b [-> Hb]]. destruct (fle_neg x b Hx Hb Hle) as [a [-> Ha]].
  unfold fdiv. rewrite !(finite_div_outcome z) by exact Hz. cbn [eval].
  rewrite !Z.sgn_neg, !Z.abs_neq by lia. apply round_monotone; [lia | lia |]. assert (units z * 2 ^ (- emin f) <= 0) by nia. nia.
Qed.

(* An integer whose exact value is below the overflow threshold converts to a
   finite value. *)
Theorem of_int_finite n : 2 * Z.abs n * 2 ^ (- emin f) < threshold f -> is_finite (of_int f n) = true.
Proof.
  intros Hn. pose proof (pow2_emin_pos f) as Hu.
  unfold of_int, of_int_outcome. cbn [eval]. unfold round.
  destruct (Z.eqb_spec (n * 2 ^ (- emin f)) 0) as [|Hne]; [reflexivity|].
  destruct (round_pos f (Z.abs (n * 2 ^ (- emin f))) 1) as [w|] eqn:E; [destruct (w =? 0); reflexivity|].
  exfalso. apply round_pos_none in E; [|lia|lia]. rewrite Z.abs_mul, (Z.abs_eq (2 ^ _)) in E by lia. nia.
Qed.

End Monotone.
