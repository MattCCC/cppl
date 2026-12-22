(* The functions of kernel/src/types.cpp and types.hpp, run from their source. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxDepth NativeCxxProgramDepth NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.


Abbreviation here name nth := ltac:(function_number "kernel/src/types.cpp" name nth) (only parsing).
Abbreviation header name nth := ltac:(function_number "kernel/include/cppl/kernel/types.hpp" name nth) (only parsing).


Definition machine (w s : nat) : bool := int_ok w && Nat.ltb s 2.
Definition unbounded (w s : nat) : bool := Nat.eqb w 0 && Nat.eqb s 0.

Lemma is_supported_width_spec : forall refuse a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse (here "is_supported_width" 0) [a]) M n (yields (VBool (int_ok w))) only_allocation.
Proof.
  intros refuse a w s M n B A W. numerals. enter. repeat bind. shapes.
  run. all: leave_truth int_ok.
Qed.
#[export] Hint Resolve is_supported_width_spec : kernel_specs.

Lemma is_machine_spec : forall refuse a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse (here "is_machine" 0) [a]) M n (yields (VBool (machine w s))) only_allocation.
Proof.
  intros refuse a w s M n B A W. numerals. enter. repeat bind. shapes.
  run. all: leave_truth machine.
Qed.
#[export] Hint Resolve is_machine_spec : kernel_specs.

Lemma is_unbounded_spec : forall refuse a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse (here "is_unbounded" 0) [a]) M n (yields (VBool (unbounded w s))) only_allocation.
Proof.
  intros refuse a w s M n B A W. numerals. enter. repeat bind. shapes.
  run. leave_truth unbounded.
Qed.
#[export] Hint Resolve is_unbounded_spec : kernel_specs.

Definition supported_int (w s : nat) : bool := machine w s || unbounded w s.
Lemma is_supported_int_spec : forall refuse a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse (here "is_supported" 0) [a]) M n (yields (VBool (supported_int w s))) only_allocation.
Proof.
  intros refuse a w s M n B A W. numerals. enter. repeat bind. shapes.
  run. all: leave_truth supported_int.
Qed.
#[export] Hint Resolve is_supported_int_spec : kernel_specs.

Lemma magnitude_spec : forall refuse a z M n,
  below n M -> gives M a (V_wide z) -> fits_wide z ->
  pure (kernel refuse (here "magnitude" 0) [a]) M n (yields (VInt (KU 128) (Z.abs z))) only_allocation.
Proof.
  intros refuse a z M n B A W. numerals. enter. repeat bind. shapes.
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
Lemma divide_magnitudes_spec : forall refuse a b x y M n q r (Q : state -> rv -> Prop) E g h u v,
  (0 <= x < 2 ^ 128)%Z -> (0 < y <= 2 ^ 127)%Z -> q < r -> r < n ->
  a = RVal (VInt (KU 128) x) -> b = RVal (VInt (KU 128) y) ->
  (forall n', n <= n' -> Q (State ((r, Cell h (VInt (KU 128) (x mod y)%Z)) :: (q, Cell g (VInt (KU 128) (x / y)%Z)) :: M) n') (RVal VUnit)) ->
  wp (kernel refuse (here "divide_magnitudes" 0) [a; b; RLoc (at_cell q); RLoc (at_cell r)]) Q E
    (State ((r, Cell h (VInt (KU 128) v)) :: (q, Cell g (VInt (KU 128) u)) :: M) n).
Proof.
  intros refuse a b x y M n q r Q E g h u v X Y L1 L2 -> -> K. numerals.
  enter. run; [apply K; lia | | ].
  all: eapply (wp_repeat (fun left s => exists k a c n', left = Z.to_nat k /\ (0 <= k <= 128)%Z /\ (a = (x / 2 ^ k) mod y)%Z /\
      (c = x / 2 ^ k / y * 2 ^ k)%Z /\ S (S (S n)) <= n' /\
      s = State ((S (S n), Cell 0 (VInt (KI 32) (k - 1))) :: (S n, Cell 0 (VInt (KU 128) y)) :: (n, Cell 0 (VInt (KU 128) x))
                 :: (r, Cell h (VInt (KU 128) a)) :: (q, Cell g (VInt (KU 128) c)) :: M) n') _ _ _ _ _ 128).
  1, 3: exists 128%Z, 0%Z, 0%Z, (S (S (S n))); rewrite (Z.div_small x (2 ^ 128)) by (power_numeral; lia);
    repeat split; try lia; power_numeral; reflexivity.
  all: intros ? s (k & a & c & n' & -> & Hk & Ea & Ec & Hn & ->).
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
  all: split_if; go; (exists (Z.to_nat (k - 1)); split; [lia|]; eexists (k - 1)%Z, _, _, (S n')); (split; [reflexivity|]); (split; [lia|]); (split; [|split; [|split; [lia | f_equal; repeat f_equal]]]).
  all: destruct (Z.leb_spec y (a * 2 + d)); try lia; rewrite ?S1, ?S2; try reflexivity.
  all: try (rewrite Ec, P2; lia).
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
Lemma divide_spec : forall refuse a b x y M n,
  below n M -> gives M a (V_wide x) -> gives M b (V_wide y) -> fits_wide x -> fits_wide y -> y <> 0%Z -> fits_wide (Z.quot x y) ->
  pure (kernel refuse (here "divide" 0) [a; b]) M n (yields (V_wide (Z.quot x y))) only_allocation.
Proof.
  intros refuse a b x y M n B A1 A2 X Y N R. rewrite signed_quotient in * by exact N. numerals. enter. repeat bind. unfold pure. run.
  eapply divide_magnitudes_spec; [ | | | | reflexivity | reflexivity | ]; [power_numeral; lia | power_numeral; lia | lia | lia | intros n' Hn].
  pose proof (quotient_bounds (Z.abs x) (Z.abs y) ltac:(lia) ltac:(lia)) as Q. run.
    all: destruct (xorb (x <? 0) (y <? 0))%Z; try discriminate; set (q := (Z.abs x / Z.abs y)%Z) in *; clearbody q; leave_number.
Qed.
Lemma remainder_spec : forall refuse a b x y M n,
  below n M -> gives M a (V_wide x) -> gives M b (V_wide y) -> fits_wide x -> fits_wide y -> y <> 0%Z ->
  pure (kernel refuse (here "remainder" 0) [a; b]) M n (yields (V_wide (Z.rem x y))) only_allocation.
Proof.
  intros refuse a b x y M n B A1 A2 X Y N. rewrite signed_remainder by exact N. numerals. enter. repeat bind. unfold pure. run.
  eapply divide_magnitudes_spec; [ | | | | reflexivity | reflexivity | ]; [power_numeral; lia | power_numeral; lia | lia | lia | intros n' Hn].
  pose proof (Z.mod_pos_bound (Z.abs x) (Z.abs y) ltac:(lia)) as Q. run.
  all: set (r := (Z.abs x mod Z.abs y)%Z) in *; clearbody r; leave_choice.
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

Lemma minimum_value_spec : forall refuse a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse (here "minimum_value" 0) [a]) M n (yields (V_wide (lowest_value w s))) only_allocation.
Proof.
  intros refuse a w s M n B A W. numerals. enter. repeat bind. shapes. unfold lowest_value. machine_case w s; run.
  all: leave_choice.
Qed.
Lemma maximum_value_spec : forall refuse a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse (here "maximum_value" 0) [a]) M n (yields (V_wide (highest_value w s))) only_allocation.
Proof.
  intros refuse a w s M n B A W. numerals. enter. repeat bind. shapes. unfold highest_value. machine_case w s; run.
  all: leave_choice.
Qed.
#[export] Hint Resolve minimum_value_spec maximum_value_spec : kernel_specs.

Lemma value_bounds : forall w s,
  (- 2 ^ 63 <= lowest_value w s <= 0 /\ 0 <= highest_value w s <= 2 ^ 64 - 1)%Z.
Proof.
  intros w s. unfold lowest_value, highest_value. power_numeral. machine_case w s; cbn [andb]; [|lia].
  destruct (Nat.eqb s 0); lia.
Qed.
Lemma is_representable_spec : forall refuse a b w s z M n,
  below n M -> gives M a (enc_int w s) -> gives M b (V_wide z) -> fits_width w -> fits_wide z ->
  pure (kernel refuse (here "is_representable" 0) [a; b]) M n (yields (VBool (representable w s z))) only_allocation.
Proof.
  intros refuse a b w s z M n B A1 A2 W Z. pose proof (value_bounds w s) as V. numerals. enter. repeat bind. shapes.
  unfold representable. destruct (unbounded w s) eqn:U; [|machine_case w s]; run.
  all: leave; f_equal; f_equal; cbn [andb]; booleans.
Qed.
Lemma wrap_into_spec : forall refuse a b w s z M n,
  below n M -> gives M a (enc_int w s) -> gives M b (V_wide z) -> fits_width w -> fits_wide z ->
  pure (kernel refuse (here "wrap_into" 0) [a; b]) M n (yields (V_wide (wrapped w s z))) only_allocation.
Proof.
  intros refuse a b w s z M n B A1 A2 W Z. numerals. enter. repeat bind. shapes.
  unfold wrapped. destruct (unbounded w s) eqn:U; [|machine_case w s].
  - run. leave_choice.
  - pose proof (mask_modulo 128 (Z.of_nat w) z ltac:(lia)) as K. numerals.
    pose proof (Z.mod_pos_bound z (2 ^ Z.of_nat w) ltac:(lia)) as P.
    run; rewrite K in *; set (m := (z mod 2 ^ Z.of_nat w)%Z) in *; clearbody m; try solve [arithmetic]; leave_choice.
  - run. leave_choice.
Qed.
#[export] Hint Resolve is_representable_spec wrap_into_spec : kernel_specs.

(* The alternative a type holds. *)
Definition form (T : raw_type) : nat :=
  match T with RawInt _ _ => 0 | RawValue _ _ => 1 | RawIndexed _ _ => 2 | RawFloat _ => 3 | RawInvalid => 4 end.
Ltac member_test := intros refuse p T M n B A W; enter; cbn [gives] in A; destruct T; try contradiction; go; leave; reflexivity.
Lemma is_integer_spec : forall refuse p T M n,
  below n M -> gives M (RLoc p) (enc_type T) -> fits_type T ->
  pure (kernel refuse (header "Type::is_integer" 0) [RLoc p]) M n (yields (VBool (Nat.eqb (form T) 0))) nothing.
Proof. member_test. Qed.
Lemma is_value_spec : forall refuse p T M n,
  below n M -> gives M (RLoc p) (enc_type T) -> fits_type T ->
  pure (kernel refuse (header "Type::is_value" 0) [RLoc p]) M n (yields (VBool (Nat.eqb (form T) 1))) nothing.
Proof. member_test. Qed.
Lemma is_indexed_spec : forall refuse p T M n,
  below n M -> gives M (RLoc p) (enc_type T) -> fits_type T ->
  pure (kernel refuse (header "Type::is_indexed" 0) [RLoc p]) M n (yields (VBool (Nat.eqb (form T) 2))) nothing.
Proof. member_test. Qed.
Lemma is_float_spec : forall refuse p T M n,
  below n M -> gives M (RLoc p) (enc_type T) -> fits_type T ->
  pure (kernel refuse (header "Type::is_float" 0) [RLoc p]) M n (yields (VBool (Nat.eqb (form T) 3))) nothing.
Proof. member_test. Qed.
#[export] Hint Resolve is_integer_spec is_value_spec is_indexed_spec is_float_spec : kernel_specs.
(* A reference to the integer type inside. *)
Lemma integer_type_spec : forall refuse p w s M0 M n,
  fetch M0 p = Some (enc_type (RawInt w s)) -> extends M0 M -> below n M ->
  pure (kernel refuse (header "Type::integer_type" 0) [RLoc p]) M n (refers M0 (enc_int w s)) only_allocation.
Proof. intros refuse p w s M0 M n F X B. enter. go. leave. eexists. eauto. Qed.
#[export] Hint Resolve integer_type_spec : kernel_specs.

Lemma supported_int_decodes : forall w s, supported_int w s = match decode_int_type w s with Some _ => true | None => false end.
Proof.
  intros w s. unfold supported_int, machine, unbounded, decode_int_type, int_ty_ok, int_ok.
  destruct s as [|[|s]]; cbn [Nat.ltb Nat.leb Nat.eqb]; destruct w; cbn [Nat.eqb andb orb];
    rewrite ?andb_true_r, ?andb_false_r, ?orb_false_r; cbn; try reflexivity; destruct (w <=? 63)%nat; reflexivity.
Qed.
Lemma is_supported_type_spec : forall refuse a T M n,
  below n M -> gives M a (enc_type T) -> fits_type T ->
  pure (kernel refuse (here "is_supported" 1) [a]) M n
    (yields (VBool match admit_native_type T with Some _ => true | None => false end)) only_allocation.
Proof.
  intros refuse a T M n B A W. enter. repeat bind. go.
  match goal with |- wp (recursive ?b _) _ _ _ => set (body := b) end.
  assert (Uniform : uniform body) by (unfold body; uniform_body refuse).
  assert (S : forall k T d c p N n' l, fetch M0 p = Some (enc_type T) -> fits_type T -> extends M0 N -> below n' N ->
    lookup n0 N = Some (Cell 0 (VInt (KU 64) c)) -> (0 <= c <= 4096)%Z -> (0 <= d <= 65)%Z -> raw_type_size T < k ->
    wp (recursive body [RLoc p; RVal (VInt l d)])
      (fun t r => exists v c', r = RVal (VBool v) /\ memory t = update n0 (Cell 0 (VInt (KU 64) c')) N /\ n' <= next t /\
         match decode_native_type (65 - Z.to_nat d) (4096 - Z.to_nat c) T with
         | Some (_, rem) => v = true /\ c' = (4096 - Z.of_nat rem)%Z | None => v = false end)
      (fun t e => exists c', memory t = update n0 (Cell 0 (VInt (KU 64) c')) N /\ n' <= next t /\ only_allocation e) (State N n')).
  { rename T into T0. induction k as [|k IH]; intros T d c q N n' l F1 W1 XN BN LN Hc Hd Z; [lia|].
    pose proof (BN _ _ LN) as Ln. apply wp_recursive; [exact Uniform|]. unfold body at 1.
    destruct (Z.le_gt_cases 4096 c); [replace (4096 - Z.to_nat c) with 0 by lia | destruct (Z.lt_ge_cases 64 d); [replace (65 - Z.to_nat d) with 0 by lia |]].
    1, 2: replace (decode_native_type _ _ T) with (@None (ty * nat)) by (try destruct (65 - Z.to_nat d); reflexivity);
      run; try (exfalso; lia); eexists _, _; repeat split; lia.
    replace (65 - Z.to_nat d) with (S (65 - Z.to_nat (d + 1))) by lia.
    replace (4096 - Z.to_nat c) with (S (4096 - Z.to_nat (c + 1))) by lia.
    set (decode := decode_native_type (65 - Z.to_nat (d + 1))) in *. set (budget := 4096 - Z.to_nat (c + 1)) in *.
    destruct T as [w s | i ts | x ts | f |]; try contradiction; cbn [decode_native_type]; fold decode.
    3: destruct ts as [|T [|T' ts]].
    all: known_members; run.
    all: try (exfalso; cbn [List.length map form] in *; first [lia | congruence]).
    all: try (eexists; split; [reflexivity | split; [lia | assumption]]).
    all: try (eexists _, _; split; [reflexivity | split; [reflexivity | split; [lia | ]]]).
    all: try reflexivity.
    all: try (replace ((0 <? String.length i)%nat && (String.length i <=? 4096)%nat && (List.length ts <=? 256)%nat) with false
      by (symmetry; autorewrite with truths; lia); reflexivity).
    all: try (replace (0 <? x)%Z with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    - rewrite supported_int_decodes. destruct (decode_int_type w s); cbn [pack_type]; [split; [reflexivity | lia] | reflexivity].
    - assert (Eb : ((0 <? String.length i)%nat && (String.length i <=? 4096)%nat && (List.length ts <=? 256)%nat) = true) by (autorewrite with truths; lia).
      eapply (wp_each_element (fun j t => exists rem u, t = State ((n', Cell 0 (VInt (KU 32) d)) :: update n0 (Cell 0 (VInt (KU 64) (4096 - Z.of_nat rem))) N) u /\
        n' < u /\ rem <= budget /\
        match decode_type_vector decode budget ts with
        | Some (_, f) => exists us, decode_type_vector decode rem (skipn j ts) = Some (us, f)
        | None => decode_type_vector decode rem (skipn j ts) = None end) M0); [known_tac | cbn [memory]; extends_tac | | |].
      + exists budget. eexists. replace (4096 - Z.of_nat budget)%Z with (c + 1)%Z by lia. split; [reflexivity | split; [lia | split; [lia |]]].
        cbn [skipn]. destruct (decode_type_vector decode budget ts) as [[us f]|]; eauto.
      + intros j v p' s Hj Fp _ (rem & u & -> & Hu & Hrem & V). rewrite nth_error_map in Hj.
        destruct (nth_error ts j) as [T|] eqn:Et; [|discriminate]. injection Hj as <-.
        assert (Sk : skipn j ts = T :: skipn (S j) ts) by (clear - Et; revert ts Et; induction j; intros [|x ts] Et; try discriminate; cbn in *; [congruence | auto]).
        rewrite Sk in V. cbn [decode_type_vector] in V.
        run. eapply wp_mono; [eapply IH; [known_tac | eapply every_nth; eassumption | extends_tac | below_tac | lookup_tac | lia | lia | size_tac] | |]; cbn [memory next].
        * intros [m u'] r (v & c' & -> & Em & Hn & G). cbn [memory next] in *. subst m. settle.
          fold decode in G. replace (4096 - Z.to_nat (4096 - Z.of_nat rem)) with rem in G by lia.
          destruct (decode rem T) as [[U k']|] eqn:ED.
          -- destruct G as [-> ->]. pose proof (proj2 (native_type_admission_refines _ _ _ _ _ ED)). run.
             exists k', u'. split; [reflexivity | split; [lia | split; [lia | ]]].
             destruct (decode_type_vector decode budget ts) as [[us f]|].
             ++ destruct V as [us' V]. destruct (decode_type_vector decode k' (skipn (S j) ts)) as [[us'' f']|]; [|discriminate]. injection V as _ <-. eauto.
             ++ destruct (decode_type_vector decode k' (skipn (S j) ts)) as [[us'' f']|]; [discriminate | reflexivity].
          -- subst v. run. eexists _, _. split; [reflexivity | split; [reflexivity | split; [lia | ]]]. rewrite Eb.
             destruct (decode_type_vector decode budget ts) as [[us f]|]; [destruct V; discriminate | reflexivity].
        * intros [m u'] r (c' & Em & Hn & G). cbn [memory next] in *. subst m. settle. run.
          eexists. split; [reflexivity | split; [lia | assumption]].
      + intros s (rem & u & -> & Hu & Hrem & V). rewrite length_map, skipn_all in V. cbn [decode_type_vector] in V. run.
        eexists _, _. split; [reflexivity | split; [reflexivity | split; [lia | ]]]. rewrite Eb.
        destruct (decode_type_vector decode budget ts) as [[us f]|]; [|discriminate]. destruct V as [us' V]. injection V as _ <-.
        split; reflexivity.
    - assert (Eb : (0 <? x)%Z = true) by (apply Z.ltb_lt; lia).
      eapply wp_mono; [eapply IH; [known_tac | assumption | extends_tac | below_tac | lookup_tac | lia | lia | size_tac] | |]; cbn [memory next].
      + intros [m u] r (v & c' & -> & Em & Hn & G). cbn [memory next] in *. subst m. settle. run.
        eexists _, _. split; [reflexivity | split; [reflexivity | split; [lia |]]]. rewrite Eb.
        fold decode budget in G. destruct (decode budget T) as [[U rem]|]; assumption.
      + intros [m u] r (c' & Em & Hn & G). cbn [memory next] in *. subst m. settle. run.
        eexists. split; [reflexivity | split; [lia | assumption]].
    - destruct f as [|f]; [|discriminate]. split; [reflexivity | lia].
    - destruct f as [|[|f]]; cbn [decode_float_type pack_type]; [exfalso; match goal with H : _ |- _ => solve [cbn in H; lia] end | split; [reflexivity | lia] | apply Z.eqb_neq; lia]. }
  eapply wp_mono; [eapply S; [known_tac | exact W | extends_tac | below_tac | lookup_tac | lia | lia | apply Nat.lt_succ_diag_r] | |]; cbn [memory next].
  - intros [m u] r (v & c' & -> & Em & Hn & G). cbn [memory next update] in *. rewrite Nat.eqb_refl in Em. subst m. run.
    leave. unfold admit_native_type. destruct (decode_native_type _ _ T) as [[U rem]|]; cbn [option_map fst]; [destruct G as [-> _] | subst v]; reflexivity.
  - intros [m u] r (c' & Em & Hn & G). cbn [memory next update] in *. rewrite Nat.eqb_refl in Em. subst m. run.
Qed.

(* The same questions about the types of the model. *)
Ltac model_type known := intros; eapply pure_weaken; [eapply known; [eassumption | eassumption | apply ty_fits_iff; assumption] |
  intros ? Y; match goal with T : ty |- _ => destruct T end; exact Y | auto].
Lemma is_integer_type_spec : forall refuse p T M n, below n M -> gives M (RLoc p) (enc_ty T) -> ty_fits T ->
  pure (kernel refuse (header "Type::is_integer" 0) [RLoc p]) M n
    (yields (VBool match T with TInt _ _ => true | _ => false end)) nothing.
Proof. model_type is_integer_spec. Qed.
Lemma is_value_type_spec : forall refuse p T M n, below n M -> gives M (RLoc p) (enc_ty T) -> ty_fits T ->
  pure (kernel refuse (header "Type::is_value" 0) [RLoc p]) M n
    (yields (VBool match T with TValue _ _ => true | _ => false end)) nothing.
Proof. model_type is_value_spec. Qed.
Lemma is_indexed_type_spec : forall refuse p T M n, below n M -> gives M (RLoc p) (enc_ty T) -> ty_fits T ->
  pure (kernel refuse (header "Type::is_indexed" 0) [RLoc p]) M n
    (yields (VBool match T with TIndexed _ _ => true | _ => false end)) nothing.
Proof. model_type is_indexed_spec. Qed.
Lemma is_float_type_spec : forall refuse p T M n, below n M -> gives M (RLoc p) (enc_ty T) -> ty_fits T ->
  pure (kernel refuse (header "Type::is_float" 0) [RLoc p]) M n
    (yields (VBool match T with TFloat _ => true | _ => false end)) nothing.
Proof. model_type is_float_spec. Qed.
Lemma integer_of_type_spec : forall refuse p w s M0 M n,
  fetch M0 p = Some (enc_ty (TInt w s)) -> extends M0 M -> below n M ->
  pure (kernel refuse (header "Type::integer_type" 0) [RLoc p]) M n (refers M0 (V_int w s)) only_allocation.
Proof. intros. eapply integer_type_spec; eassumption. Qed.
#[export] Hint Resolve is_integer_type_spec is_value_type_spec is_indexed_type_spec is_float_type_spec integer_of_type_spec : kernel_specs.
