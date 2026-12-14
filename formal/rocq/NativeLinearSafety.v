(* Contracts for the checked arithmetic changes in kernel/src/linear.cpp.
   These are mathematical statements about the specified primitive results;
   the C++ builtin and full source semantics are not proved by this module. *)
From Stdlib Require Import ZArith Lia Bool.
From CppL Require Import NativeArithmeticCertificate.
Open Scope Z_scope.

Definition checked_subtract (a b : Z) := checked_wide (a-b).
Definition checked_negation (a : Z) := checked_wide (a*(-1)).

Theorem checked_subtract_exact : forall a b r,
  checked_subtract a b = Some r ->
  r = a-b /\ -wide_limit <= r < wide_limit.
Proof. intros a b r E. apply checked_wide_exact. exact E. Qed.

Theorem checked_negation_exact : forall a r,
  checked_negation a = Some r ->
  r = -a /\ -wide_limit <= r < wide_limit.
Proof.
  intros a r E. unfold checked_negation in E.
  apply checked_wide_exact in E as [H B]. split; lia.
Qed.

Example checked_negation_minimum_refused :
  checked_negation (-wide_limit) = None.
Proof. vm_compute. reflexivity. Qed.

Example subtract_minimum_from_itself :
  checked_subtract (-wide_limit) (-wide_limit) = Some 0.
Proof. vm_compute. reflexivity. Qed.

(* C++ quotient truncates towards zero. Given quotient and remainder
   satisfying the division identity and |r| < d, this is mathematical ceil.
   It does not evaluate -n in the bounded representation. *)
Definition ceil_from_quotient (q r : Z) := if 0 <? r then q+1 else q.

Lemma ceil_from_quotient_bounds : forall n d q r,
  0 < d -> n = q*d+r -> -d < r < d ->
  (ceil_from_quotient q r - 1)*d < n <= ceil_from_quotient q r*d.
Proof.
  intros n d q r Hd Hn Hr. unfold ceil_from_quotient.
  destruct (0 <? r) eqn:E.
  - apply Z.ltb_lt in E. split; nia.
  - apply Z.ltb_ge in E. split; nia.
Qed.

Theorem ceil_from_quotient_correct : forall n d q r,
  0 < d -> n = q*d+r -> -d < r < d ->
  ceil_from_quotient q r = - ((-n)/d).
Proof.
  intros n d q r Hd Hn Hr.
  pose proof (ceil_from_quotient_bounds n d q r Hd Hn Hr) as B.
  set (c := ceil_from_quotient q r) in *.
  assert (E : (-n)/d = -c).
  { symmetry. apply (Z.div_unique_pos (-n) d (-c) (c*d-n)); nia. }
  lia.
Qed.

(* The result lies in signed Wide whenever the dividend does and the divisor
   is positive. Hence the final q+1 in the positive-remainder branch fits. *)
Theorem ceil_from_quotient_fits : forall n d q r,
  0 < d -> n = q*d+r -> -d < r < d ->
  -wide_limit <= n < wide_limit ->
  -wide_limit <= ceil_from_quotient q r < wide_limit.
Proof.
  intros n d q r Hd Hn Hr Hwide.
  pose proof (ceil_from_quotient_bounds n d q r Hd Hn Hr) as [L U].
  set (c := ceil_from_quotient q r) in *.
  assert (W : 0 < wide_limit) by (unfold wide_limit; apply Z.pow_pos_nonneg; lia).
  split.
  - destruct (Z_le_gt_dec (-wide_limit) c) as [H|H]; [exact H|].
    assert (c < 0) by lia.
    assert (P : 0 <= (-c)*(d-1)) by (apply Z.mul_nonneg_nonneg; lia).
    assert (c*d <= c) by nia. lia.
  - destruct (Z_lt_ge_dec c wide_limit) as [H|H]; [exact H|].
    assert (0 <= c-1) by lia.
    assert (P : 0 <= (c-1)*(d-1)) by (apply Z.mul_nonneg_nonneg; lia).
    assert (c-1 <= (c-1)*d) by nia.
    lia.
Qed.
