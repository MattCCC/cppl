(* The functions of kernel/src/types.cpp and types.hpp, run from their source. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.


Abbreviation here name nth := ltac:(function_number "kernel/src/types.cpp" name nth) (only parsing).
Abbreviation header name nth := ltac:(function_number "kernel/include/cppl/kernel/types.hpp" name nth) (only parsing).

#[export] Hint Extern 2 (fits_width _) => fits_tac : kernel_specs.
#[export] Hint Extern 2 (fits_byte _) => fits_tac : kernel_specs.
#[export] Hint Extern 2 (fits_wide _) => fits_tac : kernel_specs.

Definition machine (w s : nat) : bool := int_ok w && Nat.ltb s 2.
Definition unbounded (w s : nat) : bool := Nat.eqb w 0 && Nat.eqb s 0.

Lemma is_supported_width_spec : forall refuse fuel a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse fuel (here "is_supported_width" 0) [a]) M n (yields (VBool (int_ok w))) only_allocation.
Proof.
  intros refuse fuel a w s M n B A W. numerals. enter. repeat bind. shapes.
  run. all: leave_truth int_ok.
Qed.
#[export] Hint Resolve is_supported_width_spec : kernel_specs.

Lemma is_machine_spec : forall refuse fuel a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse fuel (here "is_machine" 0) [a]) M n (yields (VBool (machine w s))) only_allocation.
Proof.
  intros refuse fuel a w s M n B A W. numerals. enter. repeat bind. shapes.
  run. all: leave_truth machine.
Qed.
#[export] Hint Resolve is_machine_spec : kernel_specs.

Lemma is_unbounded_spec : forall refuse fuel a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse fuel (here "is_unbounded" 0) [a]) M n (yields (VBool (unbounded w s))) only_allocation.
Proof.
  intros refuse fuel a w s M n B A W. numerals. enter. repeat bind. shapes.
  run. leave_truth unbounded.
Qed.
#[export] Hint Resolve is_unbounded_spec : kernel_specs.

Definition supported_int (w s : nat) : bool := machine w s || unbounded w s.
Lemma is_supported_int_spec : forall refuse fuel a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse fuel (here "is_supported" 0) [a]) M n (yields (VBool (supported_int w s))) only_allocation.
Proof.
  intros refuse fuel a w s M n B A W. numerals. enter. repeat bind. shapes.
  run. all: leave_truth supported_int.
Qed.
#[export] Hint Resolve is_supported_int_spec : kernel_specs.

Lemma magnitude_spec : forall refuse fuel a z M n,
  below n M -> gives M a (V_wide z) -> fits_wide z ->
  pure (kernel refuse fuel (here "magnitude" 0) [a]) M n (yields (VInt (KU 128) (Z.abs z))) only_allocation.
Proof.
  intros refuse fuel a z M n B A W. numerals. enter. repeat bind. shapes.
  run. all: leave_number.
Qed.
#[export] Hint Resolve magnitude_spec : kernel_specs.

(* One step of long division: t = q y + a, and the next digit is d. *)
Lemma long_division : forall t y d, (0 < y)%Z -> (0 <= d < 2)%Z ->
  let a := (t mod y)%Z in
  ((2 * t + d) mod y = if y <=? a * 2 + d then a * 2 + d - y else a * 2 + d)%Z /\
  ((2 * t + d) / y = if y <=? a * 2 + d then t / y * 2 + 1 else t / y * 2)%Z.
Proof.
  intros t y d Hy Hd a. pose proof (Z.div_mod t y ltac:(lia)) as E. pose proof (Z.mod_pos_bound t y Hy) as B.
  fold a in E, B. set (q := (t / y)%Z) in *. destruct (Z.leb_spec y (a * 2 + d)) as [L|L]; split; symmetry.
  - apply Z.mod_unique with (q * 2 + 1)%Z; nia.
  - apply Z.div_unique with (a * 2 + d - y)%Z; nia.
  - apply Z.mod_unique with (q * 2)%Z; nia.
  - apply Z.div_unique with (a * 2 + d)%Z; nia.
Qed.
(* Long division. The quotient and the remainder are two objects of the
   caller, its newest. *)
Lemma divide_magnitudes_spec : forall refuse fuel a b x y M n q r (Q : state -> rv -> Prop) E g h u v,
  (0 <= x < 2 ^ 128)%Z -> (0 < y <= 2 ^ 127)%Z -> q < r -> r < n ->
  a = RVal (VInt (KU 128) x) -> b = RVal (VInt (KU 128) y) ->
  (forall n', n <= n' -> Q (State ((r, Cell h (VInt (KU 128) (x mod y)%Z)) :: (q, Cell g (VInt (KU 128) (x / y)%Z)) :: M) n') (RVal VUnit)) ->
  wp (kernel refuse fuel (here "divide_magnitudes" 0) [a; b; RLoc (at_cell q); RLoc (at_cell r)]) Q E
    (State ((r, Cell h (VInt (KU 128) v)) :: (q, Cell g (VInt (KU 128) u)) :: M) n).
Proof.
  intros refuse fuel a b x y M n q r Q E g h u v X Y L1 L2 -> -> K. numerals.
  enter. run; [apply K; lia | | ].
  all: eapply (wp_repeat (fun s => exists k a c n', (0 <= k <= 128)%Z /\ (a = (x / 2 ^ k) mod y)%Z /\
      (c = x / 2 ^ k / y * 2 ^ k)%Z /\ S (S (S n)) <= n' /\
      s = State ((S (S n), Cell 0 (VInt (KI 32) (k - 1))) :: (S n, Cell 0 (VInt (KU 128) y)) :: (n, Cell 0 (VInt (KU 128) x))
                 :: (r, Cell h (VInt (KU 128) a)) :: (q, Cell g (VInt (KU 128) c)) :: M) n')).
  1, 3: exists 128%Z, 0%Z, 0%Z, (S (S (S n))); rewrite (Z.div_small x (2 ^ 128)) by (power_numeral; lia);
    repeat split; try lia; power_numeral; reflexivity.
  all: intros s (k & a & c & n' & Hk & Ea & Ec & Hn & ->).
  all: pose proof (Z.mod_pos_bound (x / 2 ^ k) y ltac:(lia)) as Ba; rewrite <- Ea in Ba.
  all: assert (Bc : (0 <= c <= x)%Z) by
    (pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)) as P; pose proof (quotient_bounds x (2 ^ k) ltac:(lia) P);
     pose proof (quotient_bounds (x / 2 ^ k) y ltac:(lia) ltac:(lia)); pose proof (Z.mul_div_le x (2 ^ k) P); nia).
  all: pose proof (quotient_bounds x (2 ^ (k - 1)) ltac:(lia)) as Bx.
  all: go; split_if.
  2, 4: assert (k = 0%Z) by lia; subst k; rewrite Z.pow_0_r, Z.div_1_r in Ea, Ec; rewrite Z.mul_1_r in Ec; subst a c;
    go; apply K; lia.
  all: pose proof (Z.pow_pos_nonneg 2 (k - 1) ltac:(lia) ltac:(lia)) as Pk; specialize (Bx Pk).
  all: assert (P2 : (2 ^ k = 2 ^ (k - 1) * 2)%Z) by
    (replace k with (Z.succ (k - 1)) at 1 by lia; rewrite Z.pow_succ_r by lia; lia).
  all: pose proof (digit_below x k ltac:(lia)) as Ex; remember ((x / 2 ^ (k - 1)) mod 2)%Z as d eqn:Ed.
  all: assert (Bd : (0 <= d < 2)%Z) by (subst d; apply Z.mod_pos_bound; lia).
  all: go; rewrite land_low in *; rewrite <- Ed in *; rewrite lor_bit in * by lia.
  all: pose proof (long_division (x / 2 ^ k) y d ltac:(lia) Bd) as [S1 S2]; cbv zeta in S1, S2; rewrite <- Ex, <- Ea in S1, S2.
  all: split_if; go; (eexists (k - 1)%Z, _, _, n'); (split; [lia|]); (split; [|split; [|split; [lia | f_equal; repeat f_equal]]]).
  all: rewrite ?(proj2 (Z.leb_le y (a * 2 + d)) H0), ?(proj2 (Z.leb_gt y (a * 2 + d)) H0) in S1, S2; rewrite ?S1, ?S2; try reflexivity.
  2, 4: rewrite Ec, P2; lia.
  all: rewrite Z.mul_1_l, Z.mod_small by (pose proof (Z.pow_le_mono_r 2 (k - 1) 127 ltac:(lia) ltac:(lia)); power_numeral; lia).
  all: rewrite Ec, P2, Z.mul_assoc, lor_low_power by lia; lia.
Qed.

(* C++'s truncated quotient and remainder. *)
Lemma signed_quotient : forall x y, y <> 0%Z ->
  Z.quot x y = (if xorb (x <? 0) (y <? 0) then - (Z.abs x / Z.abs y) else Z.abs x / Z.abs y)%Z.
Proof.
  intros x y N. rewrite (Z.quot_div x y N). destruct (Z.ltb_spec x 0), (Z.ltb_spec y 0); cbn [xorb];
    (destruct (Z.eq_dec x 0) as [->|]; [rewrite ?Z.div_0_l by lia; lia | rewrite ?(Z.sgn_neg x), ?(Z.sgn_pos x), ?(Z.sgn_neg y), ?(Z.sgn_pos y) by lia; lia]).
Qed.
Lemma signed_remainder : forall x y, y <> 0%Z ->
  Z.rem x y = (if (x <? 0) then - (Z.abs x mod Z.abs y) else Z.abs x mod Z.abs y)%Z.
Proof.
  intros x y N. rewrite (Z.rem_mod x y N). destruct (Z.ltb_spec x 0);
    (destruct (Z.eq_dec x 0) as [->|]; [rewrite ?Z.mod_0_l by lia; lia | rewrite ?(Z.sgn_neg x), ?(Z.sgn_pos x) by lia; lia]).
Qed.
Lemma divide_spec : forall refuse fuel a b x y M n,
  below n M -> gives M a (V_wide x) -> gives M b (V_wide y) -> fits_wide x -> fits_wide y -> y <> 0%Z -> fits_wide (Z.quot x y) ->
  pure (kernel refuse fuel (here "divide" 0) [a; b]) M n (yields (V_wide (Z.quot x y))) only_allocation.
Proof.
  intros refuse fuel a b x y M n B A1 A2 X Y N R. rewrite signed_quotient in * by exact N. numerals. enter. repeat bind. unfold pure. run.
  eapply divide_magnitudes_spec; [ | | | | reflexivity | reflexivity | ]; [power_numeral; lia | power_numeral; lia | lia | lia | intros n' Hn].
  pose proof (quotient_bounds (Z.abs x) (Z.abs y) ltac:(lia) ltac:(lia)) as Q. run.
    all: destruct (xorb (x <? 0) (y <? 0))%Z; try discriminate; set (q := (Z.abs x / Z.abs y)%Z) in *; clearbody q; leave_number.
Qed.
Lemma remainder_spec : forall refuse fuel a b x y M n,
  below n M -> gives M a (V_wide x) -> gives M b (V_wide y) -> fits_wide x -> fits_wide y -> y <> 0%Z ->
  pure (kernel refuse fuel (here "remainder" 0) [a; b]) M n (yields (V_wide (Z.rem x y))) only_allocation.
Proof.
  intros refuse fuel a b x y M n B A1 A2 X Y N. rewrite signed_remainder by exact N. numerals. enter. repeat bind. unfold pure. run.
  eapply divide_magnitudes_spec; [ | | | | reflexivity | reflexivity | ]; [power_numeral; lia | power_numeral; lia | lia | lia | intros n' Hn].
  pose proof (Z.mod_pos_bound (Z.abs x) (Z.abs y) ltac:(lia)) as Q. run.
  all: set (r := (Z.abs x mod Z.abs y)%Z) in *; clearbody r; leave_number.
Qed.
#[export] Hint Resolve divide_spec remainder_spec : kernel_specs.

Definition lowest_value (w s : nat) : Z := if machine w s && Nat.eqb s 0 then (- 2 ^ (Z.of_nat w - 1))%Z else 0%Z.
Definition highest_value (w s : nat) : Z :=
  if machine w s then if Nat.eqb s 0 then (2 ^ (Z.of_nat w - 1) - 1)%Z else (2 ^ Z.of_nat w - 1)%Z else 0%Z.
Definition representable (w s : nat) (z : Z) : bool :=
  if unbounded w s then (- (2 ^ 127 - 1) <=? z)%Z && (z <=? 2 ^ 127 - 1)%Z
  else machine w s && (lowest_value w s <=? z)%Z && (z <=? highest_value w s)%Z.
Definition wrapped (w s : nat) (z : Z) : Z :=
  if unbounded w s then z else if machine w s then
    let m := (z mod 2 ^ Z.of_nat w)%Z in
    if Nat.eqb s 0 && (2 ^ (Z.of_nat w - 1) <=? m)%Z then (m - 2 ^ Z.of_nat w)%Z else m
  else 0%Z.

Lemma machine_facts : forall w s, machine w s = true ->
  1 <= w <= 64 /\ s < 2 /\ (0 < 2 ^ (Z.of_nat w - 1) <= 9223372036854775808)%Z /\
  (2 ^ Z.of_nat w = 2 * 2 ^ (Z.of_nat w - 1))%Z.
Proof.
  intros w s H. unfold machine, int_ok in H. autorewrite with truths in H. destruct H as [[H1 H2] H3].
  repeat split; try lia.
  - apply (Z.pow_le_mono_r 2 (Z.of_nat w - 1) 63); lia.
  - rewrite <- Z.pow_succ_r by lia. f_equal. lia.
Qed.
Ltac machine_case w s :=
  let H := fresh "Machine" in destruct (machine w s) eqn:H; [pose proof (machine_facts w s H) as (? & ? & ? & ?)|].

Lemma minimum_value_spec : forall refuse fuel a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse fuel (here "minimum_value" 0) [a]) M n (yields (V_wide (lowest_value w s))) only_allocation.
Proof.
  intros refuse fuel a w s M n B A W. numerals. enter. repeat bind. shapes. unfold lowest_value. machine_case w s; run.
  all: leave_choice.
Qed.
Lemma maximum_value_spec : forall refuse fuel a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse fuel (here "maximum_value" 0) [a]) M n (yields (V_wide (highest_value w s))) only_allocation.
Proof.
  intros refuse fuel a w s M n B A W. numerals. enter. repeat bind. shapes. unfold highest_value. machine_case w s; run.
  all: leave_choice.
Qed.
#[export] Hint Resolve minimum_value_spec maximum_value_spec : kernel_specs.

Lemma value_bounds : forall w s,
  (- 2 ^ 63 <= lowest_value w s <= 0 /\ 0 <= highest_value w s <= 2 ^ 64 - 1)%Z.
Proof.
  intros w s. unfold lowest_value, highest_value. power_numeral. machine_case w s; cbn [andb]; [|lia].
  destruct (Nat.eqb s 0); lia.
Qed.
Lemma is_representable_spec : forall refuse fuel a b w s z M n,
  below n M -> gives M a (enc_int w s) -> gives M b (V_wide z) -> fits_width w -> fits_wide z ->
  pure (kernel refuse fuel (here "is_representable" 0) [a; b]) M n (yields (VBool (representable w s z))) only_allocation.
Proof.
  intros refuse fuel a b w s z M n B A1 A2 W Z. pose proof (value_bounds w s) as V. numerals. enter. repeat bind. shapes.
  unfold representable. destruct (unbounded w s) eqn:U; [|machine_case w s]; run.
  all: leave; f_equal; f_equal; cbn [andb]; booleans.
Qed.
Lemma wrap_into_spec : forall refuse fuel a b w s z M n,
  below n M -> gives M a (enc_int w s) -> gives M b (V_wide z) -> fits_width w -> fits_wide z ->
  pure (kernel refuse fuel (here "wrap_into" 0) [a; b]) M n (yields (V_wide (wrapped w s z))) only_allocation.
Proof.
  intros refuse fuel a b w s z M n B A1 A2 W Z. numerals. enter. repeat bind. shapes.
  unfold wrapped. destruct (unbounded w s) eqn:U; [|machine_case w s].
  - run. leave_choice.
  - pose proof (mask_modulo 128 (Z.of_nat w) z ltac:(lia)) as K. numerals.
    pose proof (Z.mod_pos_bound z (2 ^ Z.of_nat w) ltac:(lia)) as P.
    run; rewrite K in *; set (m := (z mod 2 ^ Z.of_nat w)%Z) in *; clearbody m; try solve [arithmetic]; leave_choice.
  - run. leave_choice.
Qed.
#[export] Hint Resolve is_representable_spec wrap_into_spec : kernel_specs.
