(* binary64 and binary32 at work: concrete operations evaluated by computation,
   each the one value the declarative rounding of FloatOps.v allows
   (eval_holds), and the general theorems instantiated at the two formats.
   These are the values a C++ implementation whose double and float are IEEE
   754 binary64 and binary32, rounding to nearest, computes. *)

From Coq Require Import ZArith Lia Bool.
From CppL Require Import FloatRound FloatOps.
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
