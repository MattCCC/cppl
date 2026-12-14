(* The values and operations of an IEEE 754 binary format (SPEC.md 30,
   FLOAT-001 and FLOAT-002), on FloatRound.v's rounding.

   A value is a signed zero, a signed infinity, NaN, or a nonzero finite value
   counted in units of the least subnormal. NaN carries no sign and no
   payload: C++ fixes neither for an arithmetic result, so nothing here reads
   them, and a program that does (the sign bit of a NaN, its bits) is not
   modeled by this file.

   Each operation is stated twice. Its outcome is either a value the IEEE
   special cases fix, or an exact quotient to be rounded, with the sign a zero
   result takes. The relation holds of the outcome and every value the
   declarative rounding of FloatRound.v allows, and the evaluator computes one;
   eval_holds proves the two agree and that exactly one value is allowed, so
   evaluating a concrete operation is evaluating its semantics. *)

From Stdlib Require Import ZArith Lia Bool.
From CppL Require Import FloatRound.
Open Scope Z_scope.

Inductive float : Type :=
| FZero (negative : bool)
| FInf (negative : bool)
| FNaN
| FFin (w : Z).

Definition valid (f : format) (x : float) : Prop :=
  match x with
  | FFin w => w <> 0 /\ representable f w
  | _ => True
  end.

Definition units (x : float) : Z := match x with FFin w => w | _ => 0 end.

Definition signbit (x : float) : bool :=
  match x with
  | FZero s | FInf s => s
  | FNaN => false
  | FFin w => w <? 0
  end.

Definition is_nan (x : float) : bool := match x with FNaN => true | _ => false end.
Definition is_inf (x : float) : bool := match x with FInf _ => true | _ => false end.
Definition is_finite (x : float) : bool :=
  match x with FZero _ | FFin _ => true | _ => false end.

(* N / D units rounded to nearest, ties to even; z is the sign of an exactly
   zero result, which the operation fixes. A nonzero quotient that rounds to
   zero keeps its own sign. *)
Definition round (f : format) (z : bool) (N D : Z) : float :=
  if N =? 0 then FZero z
  else match round_pos f (Z.abs N) D with
       | None => FInf (N <? 0)
       | Some w => if w =? 0 then FZero (N <? 0) else FFin (if N <? 0 then - w else w)
       end.

(* The same rounding, stated without the algorithm. *)
Inductive rounds (f : format) (z : bool) (N D : Z) : float -> Prop :=
| rounds_zero : N = 0 -> rounds f z N D (FZero z)
| rounds_overflow :
    N <> 0 -> threshold f * D <= 2 * Z.abs N -> rounds f z N D (FInf (N <? 0))
| rounds_underflow :
    N <> 0 -> 2 * Z.abs N < threshold f * D ->
    nearest f (Z.abs N) D 0 -> ties_even f (Z.abs N) D 0 -> rounds f z N D (FZero (N <? 0))
| rounds_finite w :
    N <> 0 -> 2 * Z.abs N < threshold f * D -> w <> 0 ->
    nearest f (Z.abs N) D w -> ties_even f (Z.abs N) D w ->
    rounds f z N D (FFin (if N <? 0 then - w else w)).

(* What an operation produces before rounding. *)
Inductive outcome : Type :=
| Exact (r : float)
| Rounded (z : bool) (N D : Z).

Definition eval (f : format) (o : outcome) : float :=
  match o with Exact r => r | Rounded z N D => round f z N D end.

Definition holds (f : format) (o : outcome) (r : float) : Prop :=
  match o with Exact r' => r = r' | Rounded z N D => rounds f z N D r end.

Definition well_formed (o : outcome) : Prop :=
  match o with Exact _ => True | Rounded _ _ D => 0 < D end.

Definition fneg (x : float) : float :=
  match x with
  | FZero s => FZero (negb s)
  | FInf s => FInf (negb s)
  | FNaN => FNaN
  | FFin w => FFin (- w)
  end.

Definition fabs (x : float) : float :=
  match x with
  | FZero _ => FZero false
  | FInf _ => FInf false
  | FNaN => FNaN
  | FFin w => FFin (Z.abs w)
  end.

(* x + y. The exact sum of two finite values is the sum of their units; an
   exactly zero sum is -0 only when both are -0 (IEEE 754 6.3, rounding to
   nearest). *)
Definition add_outcome (x y : float) : outcome :=
  match x, y with
  | FNaN, _ | _, FNaN => Exact FNaN
  | FInf sx, FInf sy => if Bool.eqb sx sy then Exact (FInf sx) else Exact FNaN
  | FInf sx, _ => Exact (FInf sx)
  | _, FInf sy => Exact (FInf sy)
  | _, _ => Rounded (signbit x && signbit y) (units x + units y) 1
  end.

(* x * y. The exact product of wx and wy units is wx * wy * 2^emin units. *)
Definition mul_outcome (f : format) (x y : float) : outcome :=
  match x, y with
  | FNaN, _ | _, FNaN => Exact FNaN
  | FInf _, FZero _ | FZero _, FInf _ => Exact FNaN
  | FInf sx, _ | _, FInf sx => Exact (FInf (xorb (signbit x) (signbit y)))
  | _, _ => Rounded (xorb (signbit x) (signbit y)) (units x * units y) (2 ^ (- emin f))
  end.

(* x / y. The exact quotient of wx by wy units is wx * 2^-emin / wy units. *)
Definition div_outcome (f : format) (x y : float) : outcome :=
  match x, y with
  | FNaN, _ | _, FNaN => Exact FNaN
  | FInf _, FInf _ => Exact FNaN
  | FInf _, _ => Exact (FInf (xorb (signbit x) (signbit y)))
  | _, FInf _ => Exact (FZero (xorb (signbit x) (signbit y)))
  | FZero _, FZero _ => Exact FNaN
  | _, FZero _ => Exact (FInf (xorb (signbit x) (signbit y)))
  | _, FFin wy =>
      Rounded (xorb (signbit x) (signbit y)) (units x * 2 ^ (- emin f) * Z.sgn wy) (Z.abs wy)
  end.

(* An integer converted to the format (C++ [conv.fpint]): rounded, as an
   IEEE 754 implementation rounds it to nearest. *)
Definition of_int_outcome (f : format) (n : Z) : outcome := Rounded false (n * 2 ^ (- emin f)) 1.

Definition fadd (f : format) (x y : float) : float := eval f (add_outcome x y).
Definition fsub (f : format) (x y : float) : float := fadd f x (fneg y).
Definition fmul (f : format) (x y : float) : float := eval f (mul_outcome f x y).
Definition fdiv (f : format) (x y : float) : float := eval f (div_outcome f x y).
Definition of_int (f : format) (n : Z) : float := eval f (of_int_outcome f n).

Definition fadd_rel (f : format) (x y r : float) : Prop := holds f (add_outcome x y) r.
Definition fmul_rel (f : format) (x y r : float) : Prop := holds f (mul_outcome f x y) r.
Definition fdiv_rel (f : format) (x y r : float) : Prop := holds f (div_outcome f x y) r.
Definition of_int_rel (f : format) (n : Z) (r : float) : Prop := holds f (of_int_outcome f n) r.

(* A value of format g converted to format f (C++ [conv.double]): rounded,
   and exact where f holds it. w units of g are w * 2^(emin g - emin f) units
   of f. *)
Definition convert_outcome (g f : format) (x : float) : outcome :=
  match x with
  | FFin w =>
      if emin f <=? emin g then Rounded false (w * 2 ^ (emin g - emin f)) 1
      else Rounded false w (2 ^ (emin f - emin g))
  | _ => Exact x
  end.

Definition fconvert (g f : format) (x : float) : float := eval f (convert_outcome g f x).
Definition fconvert_rel (g f : format) (x r : float) : Prop := holds f (convert_outcome g f x) r.

(* A floating value converted to an integer type (C++ [conv.fpint]): the
   value truncated toward zero, defined only when that is in the target's
   range; a NaN or an infinity converts to nothing. *)
Definition trunc (f : format) (x : float) : Z :=
  Z.sgn (units x) * (Z.abs (units x) / 2 ^ (- emin f)).

Definition to_int_defined (f : format) (x : float) (lo hi : Z) : Prop :=
  is_finite x = true /\ lo <= trunc f x <= hi.

(* The comparisons: NaN is unordered with everything, itself included, and
   the two zeros are equal. *)
Definition fcompare (x y : float) : option comparison :=
  match x, y with
  | FNaN, _ | _, FNaN => None
  | FInf sx, FInf sy => Some (if Bool.eqb sx sy then Eq else if sx then Lt else Gt)
  | FInf sx, _ => Some (if sx then Lt else Gt)
  | _, FInf sy => Some (if sy then Gt else Lt)
  | _, _ => Some (Z.compare (units x) (units y))
  end.

Definition flt (x y : float) : bool := match fcompare x y with Some Lt => true | _ => false end.
Definition fle (x y : float) : bool :=
  match fcompare x y with Some Lt | Some Eq => true | _ => false end.
Definition feq (x y : float) : bool := match fcompare x y with Some Eq => true | _ => false end.
Definition funordered (x y : float) : bool := match fcompare x y with None => true | _ => false end.

Section Operations.

Variable f : format.

Lemma representable_opp w : representable f (- w) <-> representable f w.
Proof. unfold representable, cexp. rewrite Z.abs_opp. tauto. Qed.

Lemma round_pos_below N D :
  0 < N -> 0 < D -> 2 * N < threshold f * D -> exists w, round_pos f N D = Some w.
Proof.
  intros HN HD Hlt. destruct (round_pos f N D) as [w|] eqn:E; [eauto|].
  apply (proj1 (round_pos_none f N D HN HD)) in E. lia.
Qed.

Theorem round_rounds z N D : 0 < D -> rounds f z N D (round f z N D).
Proof.
  intros HD. unfold round.
  destruct (Z.eqb_spec N 0) as [->|HN0]; [apply rounds_zero; reflexivity|].
  assert (HN : 0 < Z.abs N) by lia.
  destruct (round_pos f (Z.abs N) D) as [w|] eqn:E.
  - assert (Hlt : 2 * Z.abs N < threshold f * D).
    { destruct (Z_lt_ge_dec (2 * Z.abs N) (threshold f * D)) as [|Hge]; [assumption|].
      assert (round_pos f (Z.abs N) D = None) by (apply round_pos_none; lia). congruence. }
    pose proof (round_pos_correct f _ _ _ HN HD E) as (Hw0 & Hn & Ht).
    destruct (Z.eqb_spec w 0) as [->|Hw].
    + apply rounds_underflow; auto.
    + apply rounds_finite; auto.
  - apply rounds_overflow; [lia|]. apply (round_pos_none f _ _ HN HD). exact E.
Qed.

Theorem rounds_round z N D r : 0 < D -> rounds f z N D r -> r = round f z N D.
Proof.
  intros HD H. unfold round.
  destruct H as [HN|HN Ht|HN Ht Hn Hties|w HN Ht Hw Hn Hties].
  - subst. reflexivity.
  - rewrite (proj2 (Z.eqb_neq N 0) HN).
    assert (Hpos : 0 < Z.abs N) by lia.
    rewrite (proj2 (round_pos_none f _ _ Hpos HD) Ht). reflexivity.
  - rewrite (proj2 (Z.eqb_neq N 0) HN).
    assert (Hpos : 0 < Z.abs N) by lia.
    destruct (round_pos_below _ _ Hpos HD Ht) as [w E]. rewrite E.
    rewrite <- (round_pos_unique f _ _ _ _ Hpos HD E Hn Hties). reflexivity.
  - rewrite (proj2 (Z.eqb_neq N 0) HN).
    assert (Hpos : 0 < Z.abs N) by lia.
    destruct (round_pos_below _ _ Hpos HD Ht) as [w' E]. rewrite E.
    rewrite <- (round_pos_unique f _ _ _ _ Hpos HD E Hn Hties).
    rewrite (proj2 (Z.eqb_neq w 0) Hw). reflexivity.
Qed.

(* The evaluator computes the one value the semantics allows. *)
Theorem eval_holds o r : well_formed o -> (holds f o r <-> r = eval f o).
Proof.
  destruct o as [r'|z N D]; cbn [holds eval well_formed]; intros Hw; [tauto|].
  split; [apply rounds_round; exact Hw | intros ->; apply round_rounds; exact Hw].
Qed.

Theorem round_valid z N D : 0 < D -> valid f (round f z N D).
Proof.
  intros HD. unfold round.
  destruct (Z.eqb_spec N 0); [exact I|].
  assert (HN : 0 < Z.abs N) by lia.
  destruct (round_pos f (Z.abs N) D) as [w|] eqn:E; [|exact I].
  destruct (Z.eqb_spec w 0); [exact I|].
  pose proof (round_pos_correct f _ _ _ HN HD E) as (_ & [Hrep _] & _).
  destruct (N <? 0); split; try lia; try exact Hrep. apply representable_opp. exact Hrep.
Qed.

Lemma eval_valid o : well_formed o -> (forall r, o = Exact r -> valid f r) -> valid f (eval f o).
Proof.
  destruct o as [r|z N D]; cbn [eval well_formed]; intros Hw He;
    [apply He; reflexivity | apply round_valid; exact Hw].
Qed.

Lemma pow2_emin_pos : 0 < 2 ^ (- emin f).
Proof. pose proof (emin_le_0 f). apply pow2_pos. lia. Qed.

Lemma add_well_formed x y : well_formed (add_outcome x y).
Proof.
  destruct x as [s|s| |w], y as [t|t| |v]; try destruct s; try destruct t;
    first [exact I | exact Z.lt_0_1].
Qed.

Lemma mul_well_formed x y : well_formed (mul_outcome f x y).
Proof. destruct x, y; first [exact I | exact pow2_emin_pos]. Qed.

Lemma div_well_formed x y : valid f y -> well_formed (div_outcome f x y).
Proof.
  intros Hy. destruct x as [s|s| |w], y as [t|t| |v]; try exact I.
  all: destruct Hy as [Hv _]; cbn [div_outcome well_formed]; lia.
Qed.

Theorem fadd_correct x y r : fadd_rel f x y r <-> r = fadd f x y.
Proof. apply eval_holds, add_well_formed. Qed.

Theorem fmul_correct x y r : fmul_rel f x y r <-> r = fmul f x y.
Proof. apply eval_holds, mul_well_formed. Qed.

Theorem fdiv_correct x y r : valid f y -> (fdiv_rel f x y r <-> r = fdiv f x y).
Proof. intros. apply eval_holds, div_well_formed. assumption. Qed.

Theorem of_int_correct n r : of_int_rel f n r <-> r = of_int f n.
Proof. apply eval_holds. exact Z.lt_0_1. Qed.

Theorem fadd_valid x y : valid f (fadd f x y).
Proof.
  apply eval_valid; [apply add_well_formed|].
  intros r. destruct x as [s|s| |w], y as [t|t| |v]; try destruct s; try destruct t;
    cbn [add_outcome Bool.eqb]; intros H; inversion H; exact I.
Qed.

Theorem fmul_valid x y : valid f (fmul f x y).
Proof.
  apply eval_valid; [apply mul_well_formed|].
  intros r. destruct x, y; cbn [mul_outcome]; intros H; inversion H; exact I.
Qed.

Theorem fdiv_valid x y : valid f y -> valid f (fdiv f x y).
Proof.
  intros Hy. apply eval_valid; [apply div_well_formed; exact Hy|].
  intros r. destruct x, y; cbn [div_outcome]; intros H; inversion H; exact I.
Qed.

(* The IEEE 754 special cases (7.2 invalid operation, 7.3 division by zero,
   6.3 the sign of a zero sum and of a product or quotient). *)
Theorem fadd_nan_l y : fadd f FNaN y = FNaN.
Proof. reflexivity. Qed.

Theorem fadd_nan_r x : fadd f x FNaN = FNaN.
Proof. destruct x; reflexivity. Qed.

Theorem fadd_inf_opposite s : fadd f (FInf s) (FInf (negb s)) = FNaN.
Proof. destruct s; reflexivity. Qed.

Theorem fadd_inf_same s : fadd f (FInf s) (FInf s) = FInf s.
Proof. destruct s; reflexivity. Qed.

Theorem fadd_inf_finite s y : is_finite y = true -> fadd f (FInf s) y = FInf s.
Proof. destruct y; try discriminate; reflexivity. Qed.

Theorem fadd_zeros s t : fadd f (FZero s) (FZero t) = FZero (s && t).
Proof. reflexivity. Qed.

Theorem fadd_cancel w : fadd f (FFin w) (FFin (- w)) = FZero false.
Proof.
  unfold fadd, eval, round. cbn [add_outcome units signbit].
  replace (w + - w) with 0 by ring. rewrite Z.eqb_refl.
  destruct (Z.ltb_spec w 0), (Z.ltb_spec (- w) 0); first [reflexivity | exfalso; lia].
Qed.

Theorem fmul_nan_l y : fmul f FNaN y = FNaN.
Proof. reflexivity. Qed.

Theorem fmul_nan_r x : fmul f x FNaN = FNaN.
Proof. destruct x; reflexivity. Qed.

Theorem fmul_zero_inf s t : fmul f (FZero s) (FInf t) = FNaN.
Proof. reflexivity. Qed.

Theorem fmul_inf_zero s t : fmul f (FInf s) (FZero t) = FNaN.
Proof. reflexivity. Qed.

Theorem fmul_inf_inf s t : fmul f (FInf s) (FInf t) = FInf (xorb s t).
Proof. reflexivity. Qed.

Theorem fdiv_nan_l y : fdiv f FNaN y = FNaN.
Proof. reflexivity. Qed.

Theorem fdiv_nan_r x : fdiv f x FNaN = FNaN.
Proof. destruct x; reflexivity. Qed.

Theorem fdiv_zero_zero s t : fdiv f (FZero s) (FZero t) = FNaN.
Proof. reflexivity. Qed.

Theorem fdiv_inf_inf s t : fdiv f (FInf s) (FInf t) = FNaN.
Proof. reflexivity. Qed.

Theorem fdiv_by_zero w t : fdiv f (FFin w) (FZero t) = FInf (xorb (w <? 0) t).
Proof. reflexivity. Qed.

Theorem fdiv_by_inf w t : fdiv f (FFin w) (FInf t) = FZero (xorb (w <? 0) t).
Proof. reflexivity. Qed.

Lemma ltb_mul a b : a <> 0 -> b <> 0 -> (a * b <? 0) = xorb (a <? 0) (b <? 0).
Proof.
  intros Ha Hb.
  destruct (Z.ltb_spec a 0), (Z.ltb_spec b 0), (Z.ltb_spec (a * b) 0); cbn [xorb];
    first [reflexivity | exfalso; nia].
Qed.

Lemma ltb_sgn w : (Z.sgn w <? 0) = (w <? 0).
Proof.
  destruct (Z.sgn_spec w) as [[H E]|[[H E]|[H E]]]; rewrite E;
    destruct (Z.ltb_spec w 0); first [reflexivity | exfalso; lia].
Qed.

Lemma round_sign z N D :
  0 < D -> signbit (round f z N D) = if N =? 0 then z else N <? 0.
Proof.
  intros HD. unfold round.
  destruct (Z.eqb_spec N 0); [reflexivity|].
  assert (HN : 0 < Z.abs N) by lia.
  destruct (round_pos f (Z.abs N) D) as [w|] eqn:E; [|reflexivity].
  pose proof (round_pos_correct f _ _ _ HN HD E) as (Hw0 & _).
  destruct (Z.eqb_spec w 0); [reflexivity|]. cbn [signbit].
  destruct (Z.ltb_spec N 0); [apply Z.ltb_lt; lia | apply Z.ltb_ge; lia].
Qed.

(* The sign of a product and of a quotient that is not NaN is the exclusive
   or of the operands' signs. *)
Theorem fmul_sign x y :
  valid f x -> valid f y -> fmul f x y <> FNaN ->
  signbit (fmul f x y) = xorb (signbit x) (signbit y).
Proof.
  intros Hx Hy Hn. pose proof pow2_emin_pos as Hu.
  destruct x as [sx|sx| |wx], y as [sy|sy| |wy]; unfold fmul in *;
    cbn [mul_outcome eval signbit units] in *;
    try reflexivity; try (exfalso; apply Hn; reflexivity).
  - unfold round. rewrite Z.mul_0_r, Z.eqb_refl. reflexivity.
  - destruct Hx as [Hx _], Hy as [Hy _].
    rewrite round_sign by exact Hu.
    destruct (Z.eqb_spec (wx * wy) 0) as [E|E].
    + exfalso. apply Z.mul_eq_0 in E. lia.
    + apply ltb_mul; auto.
Qed.

Theorem fdiv_sign x y :
  valid f x -> valid f y -> fdiv f x y <> FNaN ->
  signbit (fdiv f x y) = xorb (signbit x) (signbit y).
Proof.
  intros Hx Hy Hn. pose proof pow2_emin_pos as Hu.
  destruct x as [sx|sx| |wx], y as [sy|sy| |wy]; unfold fdiv in *;
    cbn [div_outcome eval signbit units] in *;
    try reflexivity; try (exfalso; apply Hn; reflexivity).
  destruct Hx as [Hx _], Hy as [Hy _].
  rewrite round_sign by lia.
  assert (Hs : Z.sgn wy <> 0) by (destruct (Z.sgn_spec wy) as [[? E]|[[? E]|[? E]]]; lia).
  assert (Hwu : wx * 2 ^ (- emin f) <> 0) by (intros E; apply Z.mul_eq_0 in E; lia).
  destruct (Z.eqb_spec (wx * 2 ^ (- emin f) * Z.sgn wy) 0) as [E|E].
  - exfalso. apply Z.mul_eq_0 in E. lia.
  - rewrite (ltb_mul _ _ Hwu Hs), (ltb_mul wx (2 ^ (- emin f)) Hx ltac:(lia)), ltb_sgn.
    replace (2 ^ (- emin f) <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite xorb_false_r. reflexivity.
Qed.

Theorem fadd_comm x y : fadd f x y = fadd f y x.
Proof.
  destruct x as [s|s| |w], y as [t|t| |v]; unfold fadd; cbn [add_outcome signbit units];
    try reflexivity.
  - rewrite andb_comm. reflexivity.
  - rewrite andb_comm, Z.add_0_r. reflexivity.
  - destruct s, t; reflexivity.
  - rewrite andb_comm, Z.add_0_r. reflexivity.
  - rewrite andb_comm, Z.add_comm. reflexivity.
Qed.

Theorem fmul_comm x y : fmul f x y = fmul f y x.
Proof.
  destruct x as [s|s| |w], y as [t|t| |v]; unfold fmul; cbn [mul_outcome signbit units];
    try reflexivity; rewrite xorb_comm; try reflexivity; rewrite Z.mul_comm; reflexivity.
Qed.

(* A value of the format is computed exactly: rounding a quotient that is a
   value of the format gives that value. *)
Theorem round_exact z w D : 0 < D -> w <> 0 -> representable f w -> round f z (w * D) D = FFin w.
Proof.
  intros HD Hw Hrep. unfold round.
  destruct (Z.eqb_spec (w * D) 0) as [E|E].
  { exfalso. apply Z.mul_eq_0 in E. lia. }
  replace (Z.abs (w * D)) with (Z.abs w * D) by (rewrite Z.abs_mul, (Z.abs_eq D) by lia; reflexivity).
  assert (Hrep' : representable f (Z.abs w)).
  { destruct (Z.abs_spec w) as [[_ ->]|[_ ->]]; [exact Hrep | apply representable_opp; exact Hrep]. }
  rewrite (round_pos_exact f (Z.abs w) D ltac:(lia) HD Hrep').
  destruct (Z.eqb_spec (Z.abs w) 0); [exfalso; lia|].
  destruct (Z.ltb_spec (w * D) 0); f_equal; nia.
Qed.

Theorem fadd_zero_r w s : valid f (FFin w) -> fadd f (FFin w) (FZero s) = FFin w.
Proof.
  intros [Hw Hrep]. unfold fadd, eval. cbn [add_outcome units signbit].
  replace (w + 0) with (w * 1) by ring. apply round_exact; auto; lia.
Qed.

Definition one : float := FFin (2 ^ (- emin f)).

Theorem fmul_one_r x :
  representable f (2 ^ (- emin f)) -> valid f x -> is_finite x = true -> fmul f x one = x.
Proof.
  intros Hone Hx Hfin. pose proof pow2_emin_pos as Hu.
  destruct x as [s|s| |w]; try discriminate.
  - unfold fmul, eval, one, round. cbn [mul_outcome units signbit].
    rewrite Z.mul_0_l, Z.eqb_refl.
    replace (2 ^ (- emin f) <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite xorb_false_r. reflexivity.
  - destruct Hx as [Hw Hrep]. unfold fmul, eval, one. cbn [mul_outcome units signbit].
    apply round_exact; auto.
Qed.

(* An integer of at most prec bits converts exactly. *)
Theorem of_int_exact n :
  n <> 0 -> Z.abs n < 2 ^ prec f -> - emin f <= gmax f ->
  of_int f n = FFin (n * 2 ^ (- emin f)).
Proof.
  intros Hn Hsmall Hrange. pose proof (emin_le_0 f). pose proof pow2_emin_pos as Hu.
  unfold of_int, of_int_outcome, eval.
  replace (n * 2 ^ (- emin f)) with (n * 2 ^ (- emin f) * 1) at 1 by ring.
  apply round_exact; [lia | intros E; apply Z.mul_eq_0 in E; lia |].
  assert (Hrep : representable f (Z.abs n * 2 ^ (- emin f))) by (apply representable_intro; lia).
  destruct (Z.abs_spec n) as [[_ E]|[_ E]]; rewrite E in Hrep; [exact Hrep|].
  apply representable_opp. replace (- (n * 2 ^ (- emin f))) with (- n * 2 ^ (- emin f)) by ring.
  exact Hrep.
Qed.

(* Truncation toward zero: the integer part of the value, with its sign. *)
Theorem trunc_spec x :
  Z.abs (trunc f x) * 2 ^ (- emin f) <= Z.abs (units x) < (Z.abs (trunc f x) + 1) * 2 ^ (- emin f) /\
  (trunc f x = 0 \/ (trunc f x < 0 <-> units x < 0)).
Proof.
  pose proof pow2_emin_pos as Hu. unfold trunc.
  set (u := 2 ^ (- emin f)) in *. set (w := units x).
  pose proof (Z.div_mod (Z.abs w) u ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (Z.abs w) u Hu) as Hm.
  assert (Hq : 0 <= Z.abs w / u) by (apply Z.div_pos; lia).
  destruct (Z.sgn_spec w) as [[Hp Hs]|[[Hz Hs]|[Hp Hs]]]; rewrite Hs.
  - rewrite Z.mul_1_l, (Z.abs_eq (Z.abs w / u)) by lia. split; [lia|].
    destruct (Z.eq_dec (Z.abs w / u) 0); [left; lia | right; split; intros; lia].
  - split; [lia | left; lia].
  - replace (-1 * (Z.abs w / u)) with (- (Z.abs w / u)) by ring.
    rewrite Z.abs_opp, (Z.abs_eq (Z.abs w / u)) by lia.
    split; [lia|]. destruct (Z.eq_dec (Z.abs w / u) 0); [left; lia | right; split; intros; lia].
Qed.

(* Comparisons. *)
Lemma lt_match a b : (match Z.compare a b with Lt => true | _ => false end) = (a <? b).
Proof. reflexivity. Qed.

Lemma le_match a b : (match Z.compare a b with Lt | Eq => true | Gt => false end) = (a <=? b).
Proof. unfold Z.leb. destruct (a ?= b); reflexivity. Qed.

Theorem feq_nan_l y : feq FNaN y = false.
Proof. reflexivity. Qed.

Theorem feq_nan_r x : feq x FNaN = false.
Proof. destruct x; reflexivity. Qed.

Theorem feq_zeros s t : feq (FZero s) (FZero t) = true.
Proof. reflexivity. Qed.

Theorem funordered_nan x : funordered x FNaN = true.
Proof. destruct x; reflexivity. Qed.

Theorem flt_irrefl x : flt x x = false.
Proof.
  destruct x as [s|s| |w]; unfold flt; cbn [fcompare units]; try reflexivity.
  - destruct s; reflexivity.
  - rewrite Z.compare_refl. reflexivity.
Qed.

Theorem flt_finite a b : flt (FFin a) (FFin b) = (a <? b).
Proof. unfold flt. cbn [fcompare units]. apply lt_match. Qed.

Theorem fle_finite a b : fle (FFin a) (FFin b) = (a <=? b).
Proof. unfold fle. cbn [fcompare units]. apply le_match. Qed.

Theorem flt_trans x y z : flt x y = true -> flt y z = true -> flt x z = true.
Proof.
  unfold flt.
  destruct x as [s|[|]| |w], y as [t|[|]| |v], z as [u|[|]| |r];
    cbn [fcompare units Bool.eqb]; intros H1 H2; try discriminate; try reflexivity;
    rewrite ?lt_match in *; rewrite ?Z.ltb_lt in *; first [lia | exfalso; lia].
Qed.

Theorem fle_total x y : is_nan x = false -> is_nan y = false -> fle x y = true \/ fle y x = true.
Proof.
  unfold fle.
  destruct x as [s|[|]| |w], y as [t|[|]| |v]; cbn [fcompare units Bool.eqb is_nan];
    intros Hx Hy; try discriminate; rewrite ?le_match, ?Z.leb_le;
    first [left; reflexivity | right; reflexivity | lia].
Qed.

(* The value round gives a quotient of a known sign, from round_pos. *)
Definition of_pos (r : option Z) (neg : bool) : float :=
  match r with
  | None => FInf neg
  | Some w => if w =? 0 then FZero neg else FFin (if neg then - w else w)
  end.

Lemma round_pos_form z N D : 0 < N -> round f z N D = of_pos (round_pos f N D) false.
Proof.
  intros HN. unfold round, of_pos.
  rewrite (proj2 (Z.eqb_neq N 0)) by lia. rewrite Z.abs_eq by lia.
  replace (N <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma round_neg_form z N D : N < 0 -> round f z N D = of_pos (round_pos f (- N) D) true.
Proof.
  intros HN. unfold round, of_pos.
  rewrite (proj2 (Z.eqb_neq N 0)) by lia. rewrite Z.abs_neq by lia.
  replace (N <? 0) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma round_pos_shape N D :
  0 < N -> 0 < D -> match round_pos f N D with Some w => 0 <= w | None => True end.
Proof.
  intros HN HD. destruct (round_pos f N D) as [w|] eqn:E; [|exact I].
  exact (proj1 (round_pos_correct f _ _ _ HN HD E)).
Qed.

Ltac fle_cases :=
  unfold fle;
  repeat match goal with |- context [?w =? 0] => destruct (Z.eqb_spec w 0) end;
  cbn [fcompare units Bool.eqb];
  rewrite ?le_match; first [reflexivity | apply Z.leb_le; lia].

Lemma of_pos_le_pos r1 r2 :
  match r1 with Some w => 0 <= w | None => True end ->
  match r1, r2 with Some w1, Some w2 => w1 <= w2 | None, Some _ => False | _, _ => True end ->
  fle (of_pos r1 false) (of_pos r2 false) = true.
Proof.
  intros H1 H2. destruct r1 as [w1|], r2 as [w2|]; cbn [of_pos] in *; try contradiction; fle_cases.
Qed.

Lemma of_pos_le_neg r1 r2 :
  match r2 with Some w => 0 <= w | None => True end ->
  match r2, r1 with Some w1, Some w2 => w1 <= w2 | None, Some _ => False | _, _ => True end ->
  fle (of_pos r1 true) (of_pos r2 true) = true.
Proof.
  intros H1 H2. destruct r1 as [w1|], r2 as [w2|]; cbn [of_pos] in *; try contradiction; fle_cases.
Qed.

Lemma of_pos_le_mixed r1 r2 :
  match r1 with Some w => 0 <= w | None => True end ->
  match r2 with Some w => 0 <= w | None => True end ->
  fle (of_pos r1 true) (of_pos r2 false) = true.
Proof.
  intros H1 H2. destruct r1 as [w1|], r2 as [w2|]; cbn [of_pos] in *; fle_cases.
Qed.

Lemma zero_le_of_pos z r :
  match r with Some w => 0 <= w | None => True end -> fle (FZero z) (of_pos r false) = true.
Proof. intros H. destruct r as [w|]; cbn [of_pos] in *; fle_cases. Qed.

Lemma of_pos_le_zero z r :
  match r with Some w => 0 <= w | None => True end -> fle (of_pos r true) (FZero z) = true.
Proof. intros H. destruct r as [w|]; cbn [of_pos] in *; fle_cases. Qed.

(* Rounding is monotone on signed quotients, in the order the program's own
   <= compares by: N1 / D1 <= N2 / D2 rounds to values in that order. *)
Theorem round_monotone z1 N1 D1 z2 N2 D2 :
  0 < D1 -> 0 < D2 -> N1 * D2 <= N2 * D1 -> fle (round f z1 N1 D1) (round f z2 N2 D2) = true.
Proof.
  intros HD1 HD2 Hle.
  destruct (Z.lt_trichotomy N1 0) as [N1n|[N1z|N1p]].
  - destruct (Z.lt_trichotomy N2 0) as [N2n|[N2z|N2p]].
    + rewrite (round_neg_form z1 N1 D1 N1n), (round_neg_form z2 N2 D2 N2n).
      apply of_pos_le_neg; [apply round_pos_shape; lia|].
      apply (round_pos_monotone f (- N2) D2 (- N1) D1); lia.
    + subst N2. rewrite (round_neg_form z1 N1 D1 N1n).
      change (round f z2 0 D2) with (FZero z2).
      apply of_pos_le_zero, round_pos_shape; lia.
    + rewrite (round_neg_form z1 N1 D1 N1n), (round_pos_form z2 N2 D2 N2p).
      apply of_pos_le_mixed; apply round_pos_shape; lia.
  - subst N1. change (round f z1 0 D1) with (FZero z1).
    destruct (Z.lt_trichotomy N2 0) as [N2n|[N2z|N2p]].
    + exfalso. nia.
    + subst N2. reflexivity.
    + rewrite (round_pos_form z2 N2 D2 N2p). apply zero_le_of_pos, round_pos_shape; lia.
  - assert (N2p : 0 < N2) by nia.
    rewrite (round_pos_form z1 N1 D1 N1p), (round_pos_form z2 N2 D2 N2p).
    apply of_pos_le_pos; [apply round_pos_shape; lia|].
    apply (round_pos_monotone f N1 D1 N2 D2); lia.
Qed.

(* Monotonicity of the operations themselves, on finite operands. *)
Lemma finite_fle x y :
  is_finite x = true -> is_finite y = true -> fle x y = (units x <=? units y).
Proof. intros Hx Hy. destruct x, y; try discriminate; unfold fle; cbn [fcompare units]; apply le_match. Qed.

Lemma finite_add_outcome x y :
  is_finite x = true -> is_finite y = true ->
  add_outcome x y = Rounded (signbit x && signbit y) (units x + units y) 1.
Proof. intros Hx Hy. destruct x, y; try discriminate; reflexivity. Qed.

Lemma finite_mul_outcome x y :
  is_finite x = true -> is_finite y = true ->
  mul_outcome f x y = Rounded (xorb (signbit x) (signbit y)) (units x * units y) (2 ^ (- emin f)).
Proof. intros Hx Hy. destruct x, y; try discriminate; reflexivity. Qed.

Theorem fadd_monotone x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true ->
  fle x y = true -> fle (fadd f x z) (fadd f y z) = true.
Proof.
  intros Hx Hy Hz Hle. rewrite (finite_fle x y Hx Hy) in Hle. apply Z.leb_le in Hle.
  unfold fadd. rewrite (finite_add_outcome x z Hx Hz), (finite_add_outcome y z Hy Hz).
  cbn [eval]. apply round_monotone; lia.
Qed.

Theorem fmul_monotone x y z :
  is_finite x = true -> is_finite y = true -> is_finite z = true -> 0 <= units z ->
  fle x y = true -> fle (fmul f x z) (fmul f y z) = true.
Proof.
  intros Hx Hy Hz Hz0 Hle. pose proof pow2_emin_pos as Hu.
  rewrite (finite_fle x y Hx Hy) in Hle. apply Z.leb_le in Hle.
  unfold fmul. rewrite (finite_mul_outcome x z Hx Hz), (finite_mul_outcome y z Hy Hz).
  cbn [eval]. apply round_monotone; [lia | lia |].
  apply Z.mul_le_mono_nonneg_r; [lia|]. apply Z.mul_le_mono_nonneg_r; lia.
Qed.

Theorem of_int_monotone m n : m <= n -> fle (of_int f m) (of_int f n) = true.
Proof.
  intros Hle. pose proof pow2_emin_pos as Hu.
  unfold of_int, of_int_outcome. cbn [eval]. apply round_monotone; [lia | lia |].
  rewrite !Z.mul_1_r. apply Z.mul_le_mono_nonneg_r; lia.
Qed.

(* Finite operands give no NaN: the rest of the case table. *)
Lemma round_not_nan z N D : is_nan (round f z N D) = false.
Proof.
  unfold round. destruct (N =? 0); [reflexivity|].
  destruct (round_pos f (Z.abs N) D) as [w|]; [|reflexivity].
  destruct (w =? 0); reflexivity.
Qed.

Theorem fadd_finite_not_nan x y :
  is_finite x = true -> is_finite y = true -> is_nan (fadd f x y) = false.
Proof. intros Hx Hy. unfold fadd. rewrite (finite_add_outcome x y Hx Hy). apply round_not_nan. Qed.

Theorem fmul_finite_not_nan x y :
  is_finite x = true -> is_finite y = true -> is_nan (fmul f x y) = false.
Proof. intros Hx Hy. unfold fmul. rewrite (finite_mul_outcome x y Hx Hy). apply round_not_nan. Qed.

Theorem fdiv_finite_not_nan x w : is_finite x = true -> is_nan (fdiv f x (FFin w)) = false.
Proof.
  intros Hx. destruct x; try discriminate; unfold fdiv; cbn [div_outcome eval]; apply round_not_nan.
Qed.

(* Conversion between formats. *)
Lemma convert_well_formed g x : well_formed (convert_outcome g f x).
Proof.
  destruct x as [s|s| |w]; cbn [convert_outcome]; try exact I.
  destruct (emin f <=? emin g) eqn:E; cbn [well_formed]; [lia|].
  apply Z.leb_gt in E. apply pow2_pos. lia.
Qed.

Theorem fconvert_correct g x r : fconvert_rel g f x r <-> r = fconvert g f x.
Proof. apply eval_holds, convert_well_formed. Qed.

Theorem fconvert_valid g x : valid f (fconvert g f x).
Proof.
  unfold fconvert. apply eval_valid; [apply convert_well_formed|].
  intros r E. destruct x as [s|s| |w]; cbn [convert_outcome] in E.
  - injection E as <-. exact I.
  - injection E as <-. exact I.
  - injection E as <-. exact I.
  - destruct (emin f <=? emin g); discriminate.
Qed.

End Operations.

(* The two formats C++ float and double are on an IEC 559 target. *)
Definition binary32 : format := Format 24 (-149) 253 ltac:(lia) ltac:(lia) ltac:(lia).
Definition binary64 : format := Format 53 (-1074) 2045 ltac:(lia) ltac:(lia) ltac:(lia).
