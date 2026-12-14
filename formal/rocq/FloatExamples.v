(* binary64 and binary32 at work: concrete operations evaluated by computation,
   each the one value the declarative rounding of FloatOps.v allows
   (eval_holds), and the general theorems instantiated at the two formats.
   These are the values a C++ implementation whose double and float are IEEE
   754 binary64 and binary32, rounding to nearest, computes. *)

From Stdlib Require Import ZArith Lia Bool.
From CppL Require Import FloatRound FloatOps FloatEncode FloatKernel.
Open Scope Z_scope.

(* The rational n / d, rounded once, as a decimal literal of the format is. *)
Definition lit64 (n d : Z) : float := round binary64 false (n * 2 ^ 1074) d.
Definition lit32 (n d : Z) : float := round binary32 false (n * 2 ^ 149) d.

(* 0.1 is 0x1.999999999999ap-4, and 0.1 + 0.2 is not 0.3. *)
Example tenth_binary64 : lit64 1 10 = FFin (7205759403792794 * 2 ^ 1018).
Proof. vm_compute. reflexivity. Qed.

Example three_tenths_binary64 : lit64 3 10 = FFin (5404319552844595 * 2 ^ 1020).
Proof. vm_compute. reflexivity. Qed.

Example tenth_plus_fifth : fadd binary64 (lit64 1 10) (lit64 1 5) = FFin (5404319552844596 * 2 ^ 1020).
Proof. vm_compute. reflexivity. Qed.

Example tenth_plus_fifth_rel :
  fadd_rel binary64 (lit64 1 10) (lit64 1 5) (FFin (5404319552844596 * 2 ^ 1020)).
Proof. apply (proj2 (fadd_correct binary64 _ _ _)). vm_compute. reflexivity. Qed.

Example tenth_plus_fifth_ne : feq (fadd binary64 (lit64 1 10) (lit64 1 5)) (lit64 3 10) = false.
Proof. vm_compute. reflexivity. Qed.

Example tenth_plus_fifth_gt : flt (lit64 3 10) (fadd binary64 (lit64 1 10) (lit64 1 5)) = true.
Proof. vm_compute. reflexivity. Qed.

Example third_binary64 :
  fdiv binary64 (of_int binary64 1) (of_int binary64 3) = FFin (6004799503160661 * 2 ^ 1020).
Proof. vm_compute. reflexivity. Qed.

(* 2^53 + 1 is halfway between 2^53 and 2^53 + 2 and goes to the even
   significand; 2^53 + 3 goes up for the same reason. *)
Example of_int_tie_down : of_int binary64 (2 ^ 53 + 1) = FFin (2 ^ 53 * 2 ^ 1074).
Proof. vm_compute. reflexivity. Qed.

Example of_int_tie_up : of_int binary64 (2 ^ 53 + 3) = FFin ((2 ^ 53 + 4) * 2 ^ 1074).
Proof. vm_compute. reflexivity. Qed.

Example of_int_tie_negative : of_int binary64 (- (2 ^ 53 + 1)) = FFin (- (2 ^ 53 * 2 ^ 1074)).
Proof. vm_compute. reflexivity. Qed.

(* Subnormals: half the least subnormal is a tie with zero, which is even, and
   keeps the quotient's sign; one and a half of it goes to two. *)
Example subnormal_half : fdiv binary64 (FFin 1) (of_int binary64 2) = FZero false.
Proof. vm_compute. reflexivity. Qed.

Example subnormal_half_negative : fdiv binary64 (FFin (-1)) (of_int binary64 2) = FZero true.
Proof. vm_compute. reflexivity. Qed.

Example subnormal_three_halves : fdiv binary64 (FFin 3) (of_int binary64 2) = FFin 2.
Proof. vm_compute. reflexivity. Qed.

(* Overflow: twice the largest finite value is infinity, and so is the largest
   value plus half its spacing; a quarter of the spacing rounds back. *)
Example overflow_double : fmul binary64 (FFin (fmax binary64)) (of_int binary64 2) = FInf false.
Proof. vm_compute. reflexivity. Qed.

Example overflow_half_spacing : fadd binary64 (FFin (fmax binary64)) (FFin (2 ^ 2044)) = FInf false.
Proof. vm_compute. reflexivity. Qed.

Example no_overflow_quarter_spacing :
  fadd binary64 (FFin (fmax binary64)) (FFin (2 ^ 2043)) = FFin (fmax binary64).
Proof. vm_compute. reflexivity. Qed.

Example overflow_negative : fmul binary64 (FFin (- fmax binary64)) (of_int binary64 2) = FInf true.
Proof. vm_compute. reflexivity. Qed.

(* NaN, infinities and signed zeros. *)
Example inf_minus_inf : fsub binary64 (FInf false) (FInf false) = FNaN.
Proof. vm_compute. reflexivity. Qed.

Example zero_over_zero : fdiv binary64 (FZero false) (FZero true) = FNaN.
Proof. vm_compute. reflexivity. Qed.

Example one_over_negative_zero : fdiv binary64 (of_int binary64 1) (FZero true) = FInf true.
Proof. vm_compute. reflexivity. Qed.

Example nan_unordered : feq FNaN FNaN = false /\ funordered FNaN FNaN = true /\ fle FNaN FNaN = false.
Proof. vm_compute. auto. Qed.

Example zeros_equal : feq (FZero true) (FZero false) = true /\ flt (FZero true) (FZero false) = false.
Proof. vm_compute. auto. Qed.

Example negative_zero_sum : fadd binary64 (FZero true) (FZero true) = FZero true.
Proof. vm_compute. reflexivity. Qed.

Example mixed_zero_sum : fadd binary64 (FZero true) (FZero false) = FZero false.
Proof. vm_compute. reflexivity. Qed.

Example cancel_positive_zero : fsub binary64 (lit64 1 10) (lit64 1 10) = FZero false.
Proof. vm_compute. reflexivity. Qed.

Example negative_zero_product : fmul binary64 (FZero false) (of_int binary64 (-3)) = FZero true.
Proof. vm_compute. reflexivity. Qed.

(* Conversion to an integer truncates toward zero. *)
Example trunc_negative : trunc binary64 (lit64 (-5) 2) = -2.
Proof. vm_compute. reflexivity. Qed.

Example trunc_below_one : trunc binary64 (lit64 999 1000) = 0.
Proof. vm_compute. reflexivity. Qed.

Example trunc_large : trunc binary64 (of_int binary64 (2 ^ 63)) = 2 ^ 63.
Proof. vm_compute. reflexivity. Qed.

(* binary32: 0.1f is 0x1.99999ap-4, and 2^24 + 1 is a tie. *)
Example tenth_binary32 : lit32 1 10 = FFin (13421773 * 2 ^ 122).
Proof. vm_compute. reflexivity. Qed.

Example of_int_tie_binary32 : of_int binary32 (2 ^ 24 + 1) = FFin (2 ^ 24 * 2 ^ 149).
Proof. vm_compute. reflexivity. Qed.

Example overflow_binary32 : fmul binary32 (FFin (fmax binary32)) (of_int binary32 2) = FInf false.
Proof. vm_compute. reflexivity. Qed.

(* float to double is exact; double to float rounds, overflows and underflows. *)
Example widen_tenth : fconvert binary32 binary64 (lit32 1 10) = FFin (13421773 * 2 ^ 1047).
Proof. vm_compute. reflexivity. Qed.

Example narrow_tenth : fconvert binary64 binary32 (lit64 1 10) = lit32 1 10.
Proof. vm_compute. reflexivity. Qed.

Example narrow_overflow : fconvert binary64 binary32 (of_int binary64 (2 ^ 128)) = FInf false.
Proof. vm_compute. reflexivity. Qed.

Example narrow_underflow : fconvert binary64 binary32 (FFin (-1)) = FZero true.
Proof. vm_compute. reflexivity. Qed.

(* The general theorems at the two formats, their premises about the format
   discharged by computation. *)
Corollary fmul_one_r_binary64 x :
  valid binary64 x -> is_finite x = true -> fmul binary64 x (one binary64) = x.
Proof.
  intros Hx Hfin. apply (fmul_one_r binary64 x); [| exact Hx | exact Hfin].
  apply (proj1 (representableb_spec binary64 _)). vm_compute. reflexivity.
Qed.

Corollary fmul_one_r_binary32 x :
  valid binary32 x -> is_finite x = true -> fmul binary32 x (one binary32) = x.
Proof.
  intros Hx Hfin. apply (fmul_one_r binary32 x); [| exact Hx | exact Hfin].
  apply (proj1 (representableb_spec binary32 _)). vm_compute. reflexivity.
Qed.

Corollary of_int_exact_binary64 n :
  n <> 0 -> Z.abs n < 2 ^ 53 -> of_int binary64 n = FFin (n * 2 ^ 1074).
Proof.
  intros Hn Hs. apply (of_int_exact binary64 n Hn Hs).
  change (- emin binary64 <= gmax binary64) with (- (-1074) <= 2045). lia.
Qed.

Corollary of_int_exact_binary32 n :
  n <> 0 -> Z.abs n < 2 ^ 24 -> of_int binary32 n = FFin (n * 2 ^ 149).
Proof.
  intros Hn Hs. apply (of_int_exact binary32 n Hn Hs).
  change (- emin binary32 <= gmax binary32) with (- (-149) <= 253). lia.
Qed.

(* The kernel's literal (FloatEncode.v) is the IEEE 754 interchange encoding:
   binary64's sign bit weighs 2^63 and its exponent field has 11 bits,
   binary32's 2^31 and 8; each value below is the bit pattern a C++ double or
   float holding it has. *)
Example layout_binary64 : span binary64 = 2 ^ 63 /\ hp binary64 = 2 ^ 52 /\ top binary64 = 2 ^ 11 - 1.
Proof. split; [|split]; vm_compute; reflexivity. Qed.

Example layout_binary32 : span binary32 = 2 ^ 31 /\ hp binary32 = 2 ^ 23 /\ top binary32 = 2 ^ 8 - 1.
Proof. split; [|split]; vm_compute; reflexivity. Qed.

(* 0x3FB999999999999A, 0x3FD3333333333334, 0x3FF0000000000000. *)
Example encode_tenth : encode binary64 (lit64 1 10) = 4591870180066957722.
Proof. vm_compute. reflexivity. Qed.

Example encode_tenth_plus_fifth :
  encode binary64 (fadd binary64 (lit64 1 10) (lit64 1 5)) = 4599075939470750516.
Proof. vm_compute. reflexivity. Qed.

Example encode_one : encode binary64 (one binary64) = 4607182418800017408.
Proof. vm_compute. reflexivity. Qed.

(* 0x7FEFFFFFFFFFFFFF, 0x0000000000000001, 0x8000000000000000. *)
Example encode_max : encode binary64 (FFin (fmax binary64)) = 9218868437227405311.
Proof. vm_compute. reflexivity. Qed.

Example encode_least : encode binary64 (FFin 1) = 1.
Proof. vm_compute. reflexivity. Qed.

Example encode_negative_zero : encode binary64 (FZero true) = 9223372036854775808.
Proof. vm_compute. reflexivity. Qed.

(* 0x7FF0000000000000, 0xFFF0000000000000, and the one NaN 0x7FF8000000000000. *)
Example encode_infinities :
  encode binary64 (FInf false) = 9218868437227405312 /\ encode binary64 (FInf true) = 18442240474082181120.
Proof. split; vm_compute; reflexivity. Qed.

Example encode_nan : encode binary64 FNaN = 9221120237041090560.
Proof. vm_compute. reflexivity. Qed.

Example decode_tenth : decode binary64 4591870180066957722 = lit64 1 10.
Proof. vm_compute. reflexivity. Qed.

(* 0x7FF0000000000001 denotes NaN but is not the literal of NaN. *)
Example noncanonical_nan :
  canonicalb binary64 9218868437227405313 = false /\ decode binary64 9218868437227405313 = FNaN.
Proof. split; vm_compute; reflexivity. Qed.

(* binary32: 0x3DCCCCCD, 0x7FC00000, 0x3F800000. *)
Example encode_tenth_binary32 : encode binary32 (lit32 1 10) = 1036831949.
Proof. vm_compute. reflexivity. Qed.

Example encode_nan_binary32 : encode binary32 FNaN = 2143289344.
Proof. vm_compute. reflexivity. Qed.

Example encode_one_binary32 : encode binary32 (one binary32) = 1065353216.
Proof. vm_compute. reflexivity. Qed.

(* The kernel's evaluation (FloatKernel.v) on bit patterns. Each value is the
   one IEEE 754 binary64 or binary32 hardware rounding to nearest gives, so
   these are also test vectors for a transcription. *)

(* 0.1 + 0.2 is 0x3FD3333333333334, and 1 / 3 is 0x3FD5555555555555. *)
Example kadd_tenth_fifth : kadd binary64 4591870180066957722 4596373779694328218 = 4599075939470750516.
Proof. vm_compute. reflexivity. Qed.

Example kdiv_third : kdiv binary64 4607182418800017408 4613937818241073152 = 4599676419421066581.
Proof. vm_compute. reflexivity. Qed.

(* Ties to even: 1 + 2^-53 is 1, 1 + 3 2^-53 is 1 + 2^-51; the least
   subnormal times 0.5, 1.5 and 2.5 is 0, 2 and 2 of it. *)
Example kadd_ties :
  kadd binary64 4607182418800017408 4368491638549381120 = 4607182418800017408 /\
  kadd binary64 4607182418800017408 4375247037990436864 = 4607182418800017410.
Proof. split; vm_compute; reflexivity. Qed.

Example kmul_subnormal_ties :
  kmul binary64 1 4602678819172646912 = 0 /\ kmul binary64 1 4609434218613702656 = 2 /\
  kmul binary64 1 4612811918334230528 = 2.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Far apart: 1 - 2^-60 is 1, by the sticky bit alone. *)
Example ksub_far : ksub binary64 4607182418800017408 4336966441157787648 = 4607182418800017408.
Proof. vm_compute. reflexivity. Qed.

(* Overflow: the largest value times 2, and 1e300 * 1e10, are +inf. *)
Example kmul_overflow :
  kmul binary64 9218868437227405311 4611686018427387904 = 9218868437227405312 /\
  kmul binary64 9094988921128908188 4756540486875873280 = 9218868437227405312.
Proof. split; vm_compute; reflexivity. Qed.

(* Gradual underflow: the least normal value divided by 3. *)
Example kdiv_subnormal : kdiv binary64 4503599627370496 4613937818241073152 = 1501199875790165.
Proof. vm_compute. reflexivity. Qed.

(* Signed zeros and NaN: -0 + -0 is -0, 0 + -0 is 0, 1 - 1 is 0, inf - inf
   is NaN, and negation leaves NaN alone. *)
Example kadd_specials :
  kadd binary64 9223372036854775808 9223372036854775808 = 9223372036854775808 /\
  kadd binary64 0 9223372036854775808 = 0 /\
  ksub binary64 4607182418800017408 4607182418800017408 = 0 /\
  ksub binary64 9218868437227405312 9218868437227405312 = 9221120237041090560 /\
  kneg binary64 9221120237041090560 = 9221120237041090560 /\ kneg binary64 0 = 9223372036854775808.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Integers: 2^53 + 1 and 2^53 + 3 tie to even; -2^127 and 2^128 - 1. *)
Example kof_int_cases :
  kof_int binary64 9007199254740993 = 4845873199050653696 /\
  kof_int binary64 9007199254740995 = 4845873199050653698 /\
  kof_int binary64 (- 2 ^ 127) = 14402511608330846208 /\
  kof_int binary64 (2 ^ 128 - 1) = 5183643171103440896.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Conversions: 0.1 to binary32, 1e39 to binary32 overflows, 1.5f widens. *)
Example kconvert_cases :
  kconvert binary64 binary32 4591870180066957722 = 1036831949 /\
  kconvert binary64 binary32 5190260616003865117 = 2139095040 /\
  kconvert binary32 binary64 1069547520 = 4609434218613702656.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Comparison: the zeros are equal, NaN is unordered, -inf < -2.5; and -2.5
   truncates to -2. *)
Example kcompare_cases :
  kcompare binary64 0 9223372036854775808 = Some Eq /\
  kcompare binary64 9221120237041090560 9221120237041090560 = None /\
  kcompare binary64 18442240474082181120 13836183955189006336 = Some Lt /\
  ktrunc binary64 13836183955189006336 = -2.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* binary32: 0.1f + 0.2f, 0.1f * 0.2f, 0.1f / 0.2f and 1.0f / 3.0f. *)
Example kernel_binary32 :
  kadd binary32 1036831949 1045220557 = 1050253722 /\
  kmul binary32 1036831949 1045220557 = 1017370379 /\
  kdiv binary32 1036831949 1045220557 = 1056964608 /\
  kdiv binary32 1065353216 1077936128 = 1051372203.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* The kernel's normalization (Normalize.v, RFC 0030 Normalization) folds a
   float primitive on literals and orders the operands of fadd and fmul: 0.1
   + 0.2 is the literal 0x3FD3333333333334, so 0.1 + 0.2 == 0.3 is false and
   0.1 + 0.2 > 0.3 is true, NaN == NaN is false, and nothing else is
   rewritten. *)
From Stdlib Require List.
Import List.ListNotations.
From CppL Require Syntax Normalize.

Definition fnf : Syntax.term -> Syntax.term := Normalize.nf (fun _ => None) (fun _ => None).
Definition d64 : Syntax.ty := Syntax.TFloat Syntax.Binary64.
Definition f64 (b : Z) : Syntax.term := Syntax.FLit Syntax.Binary64 b.
Definition tenth_fifth : Syntax.term :=
  Syntax.FPrim Syntax.FAdd d64 [f64 4591870180066957722; f64 4596373779694328218].

Example nf_tenth_fifth : fnf tenth_fifth = f64 4599075939470750516.
Proof. vm_compute. reflexivity. Qed.

Example nf_comparisons :
  fnf (Syntax.FPrim Syntax.FEq d64 [tenth_fifth; f64 4599075939470750515]) = Syntax.Lit 1 false 0 /\
  fnf (Syntax.FPrim Syntax.FLt d64 [f64 4599075939470750515; tenth_fifth]) = Syntax.Lit 1 false 1 /\
  fnf (Syntax.FPrim Syntax.FEq d64 [f64 9221120237041090560; f64 9221120237041090560]) = Syntax.Lit 1 false 0 /\
  fnf (Syntax.FPrim Syntax.FEq d64 [f64 0; f64 9223372036854775808]) = Syntax.Lit 1 false 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

Example nf_symbolic :
  fnf (Syntax.FPrim Syntax.FAdd d64 [Syntax.Var 1; Syntax.Var 0]) =
    Syntax.FPrim Syntax.FAdd d64 [Syntax.Var 0; Syntax.Var 1] /\
  fnf (Syntax.FPrim Syntax.FSub d64 [Syntax.Var 1; Syntax.Var 0]) =
    Syntax.FPrim Syntax.FSub d64 [Syntax.Var 1; Syntax.Var 0] /\
  fnf (Syntax.FPrim Syntax.FAdd d64 [Syntax.Var 0; f64 0]) =
    Syntax.FPrim Syntax.FAdd d64 [Syntax.Var 0; f64 0] /\
  fnf (Syntax.FPrim Syntax.FEq d64 [Syntax.Var 0; Syntax.Var 0]) =
    Syntax.FPrim Syntax.FEq d64 [Syntax.Var 0; Syntax.Var 0].
Proof. repeat split; vm_compute; reflexivity. Qed.
