(* The integer lemma table (RFC 0033, KERNEL.md 11). int_fact(k, ts) concludes
   row k of the table at the types ts. Each row is a closed proposition of the
   core about an integer type's truncated quotient and remainder and the
   representability of a product, and each is proven true in every
   interpretation here (int_row_sound), so the rule adds no assumption. A row
   is added only with its proof. *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing.

Open Scope Z_scope.

Definition is1 (t : term) : prop := PEq u1 t (Lit 1 false 1).
Definition is0 (t : term) : prop := PEq u1 t (Lit 1 false 0).

(* At the signed machine type of width w: two and three nested binders, a
   literal, and the primitives the rows name. *)
Definition sall2 (w : nat) (P : prop) : prop := PAll (TInt w true) (PAll (TInt w true) P).
Definition sall3 (w : nat) (P : prop) : prop := PAll (TInt w true) (sall2 w P).
Definition slit (w : nat) (v : Z) : term := Lit w true v.
Definition sp (o : op) (w : nat) (a b : term) : term := Prim o w true [a; b].

(* The same at the integer type of width w and signedness s. *)
Definition iall2 (w : nat) (s : bool) (P : prop) : prop := PAll (TInt w s) (PAll (TInt w s) P).
Definition iall3 (w : nat) (s : bool) (P : prop) : prop := PAll (TInt w s) (iall2 w s P).
Definition ip (o : op) (w : nat) (s : bool) (a b : term) : term := Prim o w s [a; b].

(* Under two binders x is #1 and d #0; under three the outermost is #2 and the
   innermost #0. *)
Definition int_row (k : nat) (ts : list ty) : option prop :=
  match k, ts with
  (* quot_mul_fits_dividend: the quotient times the divisor fits, unless the
     dividend is the least value, whose quotient by -1 wraps *)
  | 0%nat, [TInt w true] =>
      if int_ok w then
        Some (sall2 w (PImp (is0 (sp OEq w (Var 1) (slit w (min_int w true))))
                (is1 (sp MulFits w (sp OQuot w (Var 1) (Var 0)) (Var 0)))))
      else None
  (* quot_mul_fits_divisor: the same, unless the divisor is -1 *)
  | 1%nat, [TInt w true] =>
      if int_ok w then
        Some (sall2 w (PImp (is0 (sp OEq w (Var 0) (slit w (-1))))
                (is1 (sp MulFits w (sp OQuot w (Var 1) (Var 0)) (Var 0)))))
      else None
  (* mul_fits_toward_zero_nonneg: a (#2) between 0 and c (#1) times b (#0)
     fits where c times b does *)
  | 2%nat, [TInt w true] =>
      if int_ok w then
        Some (sall3 w (PImp (is1 (sp OLe w (slit w 0) (Var 2))) (PImp (is1 (sp OLe w (Var 2) (Var 1)))
                (PImp (is1 (sp MulFits w (Var 1) (Var 0))) (is1 (sp MulFits w (Var 2) (Var 0)))))))
      else None
  (* mul_fits_toward_zero_nonpos: the same for a between c and 0 *)
  | 3%nat, [TInt w true] =>
      if int_ok w then
        Some (sall3 w (PImp (is1 (sp OLe w (Var 2) (slit w 0))) (PImp (is1 (sp OLe w (Var 1) (Var 2)))
                (PImp (is1 (sp MulFits w (Var 1) (Var 0))) (is1 (sp MulFits w (Var 2) (Var 0)))))))
      else None
  (* Rows 4 and 5 hold at z too, where the quotient never wraps; at z with
     0 <= x, row 4 is the row of the natural numbers.
     quot_antitone_divisor_nonneg: x (#2) not negative over a positive
     divisor d (#1) and a larger one e (#0): x / e <= x / d *)
  | 4%nat, [TInt w true] =>
      if int_ty_ok w true then
        Some (sall3 w (PImp (is1 (sp OLe w (slit w 0) (Var 2))) (PImp (is1 (sp OLt w (slit w 0) (Var 1)))
                (PImp (is1 (sp OLe w (Var 1) (Var 0)))
                  (is1 (sp OLe w (sp OQuot w (Var 2) (Var 0)) (sp OQuot w (Var 2) (Var 1))))))))
      else None
  (* quot_antitone_divisor_nonpos: x not positive: x / d <= x / e *)
  | 5%nat, [TInt w true] =>
      if int_ty_ok w true then
        Some (sall3 w (PImp (is1 (sp OLe w (Var 2) (slit w 0))) (PImp (is1 (sp OLt w (slit w 0) (Var 1)))
                (PImp (is1 (sp OLe w (Var 1) (Var 0)))
                  (is1 (sp OLe w (sp OQuot w (Var 2) (Var 1)) (sp OQuot w (Var 2) (Var 0))))))))
      else None
  (* Rows 6 to 8 at the unsigned machine type of width w.
     quot_mul_fits_unsigned: the quotient times the divisor fits; at d = 0
     the quotient is 0 *)
  | 6%nat, [TInt w false] =>
      if int_ok w then
        Some (iall2 w false (is1 (ip MulFits w false (ip OQuot w false (Var 1) (Var 0)) (Var 0))))
      else None
  (* mul_fits_smaller: a (#2) at most c (#1) times b (#0) fits where c times
     b does *)
  | 7%nat, [TInt w false] =>
      if int_ok w then
        Some (iall3 w false (PImp (is1 (ip OLe w false (Var 2) (Var 1)))
                (PImp (is1 (ip MulFits w false (Var 1) (Var 0))) (is1 (ip MulFits w false (Var 2) (Var 0))))))
      else None
  (* quot_antitone_unsigned: over a positive divisor d (#1) and a larger one
     e (#0), x (#2) / e <= x / d *)
  | 8%nat, [TInt w false] =>
      if int_ok w then
        Some (iall3 w false (PImp (is1 (ip OLt w false (Lit w false 0) (Var 1)))
                (PImp (is1 (ip OLe w false (Var 1) (Var 0)))
                  (is1 (ip OLe w false (ip OQuot w false (Var 2) (Var 0)) (ip OQuot w false (Var 2) (Var 1)))))))
      else None
  (* quot_rem: x / d * d + x % d = x with the wrapping product and sum, at
     every integer type and every divisor: at d = 0 the quotient is 0 and the
     remainder x, and min(T) / -1 wraps to min(T), whose product with -1
     wraps back *)
  | 9%nat, [TInt w s] =>
      if int_ty_ok w s then
        Some (iall2 w s (PEq (TInt w s)
                (ip AddWrap w s (ip MulWrap w s (ip OQuot w s (Var 1) (Var 0)) (Var 0)) (ip ORem w s (Var 1) (Var 0)))
                (Var 1)))
      else None
  (* rem_self: x % x = 0 at every integer type and every x: at x = 0 the
     remainder is the dividend *)
  | 10%nat, [TInt w s] =>
      if int_ty_ok w s then
        Some (PAll (TInt w s) (PEq (TInt w s) (ip ORem w s (Var 0) (Var 0)) (Lit w s 0)))
      else None
  (* quot_self: x / x = 1 unless x is 0, where the quotient is 0; not at the
     signed type of width 1, which has no 1 *)
  | 11%nat, [TInt w s] =>
      if int_ty_ok w s && negb (s && Nat.eqb w 1) then
        Some (PAll (TInt w s) (PImp (is0 (ip OEq w s (Var 0) (Lit w s 0)))
                (PEq (TInt w s) (ip OQuot w s (Var 0) (Var 0)) (Lit w s 1))))
      else None
  | _, _ => None
  end.

(* The number of rows, which kernel/include/cppl/kernel/integer_facts.hpp's
   kIntRows is compared with (tests/architecture/formal_model.sh). *)
Definition int_rows : nat := 12.

Theorem int_row_beyond : forall k ts, (int_rows <= k)%nat -> int_row k ts = None.
Proof.
  intros k ts Hk. unfold int_rows in Hk.
  do 12 (destruct k as [|k]; [lia|]). reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* Integer facts.                                                            *)

Lemma ib2v_1 Abs b : b2v Abs b = VZ 1 <-> b = true.
Proof. destruct b; split; intros H; try discriminate; reflexivity. Qed.

Lemma ib2v_0 Abs b : b2v Abs b = VZ 0 <-> b = false.
Proof. destruct b; split; intros H; try discriminate; reflexivity. Qed.

(* At a machine width the type's range test is the machine one. *)
Lemma fits_machine : forall w z, (1 <= w)%nat ->
  tin_rangeb w true z = true <-> in_range w true z.
Proof. intros w z Hw. rewrite tin_rangeb_iff. apply tin_range_machine. exact Hw. Qed.

Lemma half_pos : forall w : nat, (1 <= w)%nat -> 0 < 2 ^ (Z.of_nat w - 1).
Proof. intros w Hw. apply Z.pow_pos_nonneg; lia. Qed.

(* The signed range is [-h, h - 1] with h = 2^(w-1). *)
Lemma srange : forall w z, (1 <= w)%nat ->
  in_range w true z <-> - 2 ^ (Z.of_nat w - 1) <= z <= 2 ^ (Z.of_nat w - 1) - 1.
Proof. intros w z Hw. unfold in_range, min_int, max_int. cbn. tauto. Qed.

(* d times x / d lies between 0 and x, on the side of x. *)
Lemma quot_mul_between : forall x d, d <> 0 ->
  (0 <= x -> 0 <= d * Z.quot x d <= x) /\ (x <= 0 -> x <= d * Z.quot x d <= 0).
Proof.
  intros x d Hd. split; intros Hx.
  - apply Z.mul_quot_le; assumption.
  - apply Z.mul_quot_ge; assumption.
Qed.

(* The quotient's magnitude times the divisor's is at most the dividend's. *)
Lemma quot_abs_bound : forall x d, d <> 0 -> Z.abs (Z.quot x d) * Z.abs d <= Z.abs x.
Proof.
  intros x d Hd. rewrite <- Z.quot_abs by exact Hd.
  rewrite Z.quot_div_nonneg by lia. rewrite Z.mul_comm. apply Z.mul_div_le. lia.
Qed.

(* The quotient by d of a value of the type is one, unless it is the least
   value over -1. *)
Lemma quot_in_range : forall w x d, (1 <= w)%nat -> in_range w true x -> d <> 0 ->
  (x <> min_int w true \/ d <> -1) -> in_range w true (Z.quot x d).
Proof.
  intros w x d Hw Hx Hd Hor. pose proof (half_pos w Hw) as Hh.
  apply (proj1 (srange _ _ Hw)) in Hx. apply (proj2 (srange _ _ Hw)).
  unfold min_int in Hor. cbn in Hor.
  pose proof (quot_abs_bound x d Hd) as Hb.
  destruct (Z.eq_dec d 1) as [->|H1]; [rewrite Z.quot_1_r; lia|].
  destruct (Z.eq_dec d (-1)) as [->|H2].
  - assert (E : Z.quot x (-1) = - x).
    { pose proof (Z.quot_opp_r x 1 ltac:(lia)) as E. rewrite Z.quot_1_r in E. exact E. }
    rewrite E. destruct Hor; lia.
  - assert (2 * Z.abs (Z.quot x d) <= Z.abs (Z.quot x d) * Z.abs d) by nia. lia.
Qed.

Lemma mul_quot_in_range : forall w x d, (1 <= w)%nat -> in_range w true x -> d <> 0 ->
  in_range w true (Z.quot x d * d).
Proof.
  intros w x d Hw Hx Hd. pose proof (half_pos w Hw) as Hh.
  apply (proj1 (srange _ _ Hw)) in Hx. apply (proj2 (srange _ _ Hw)).
  rewrite Z.mul_comm. destruct (quot_mul_between x d Hd) as [Hp Hn].
  destruct (Z.le_ge_cases 0 x) as [Hx0|Hx0]; [specialize (Hp Hx0)|specialize (Hn ltac:(lia))]; lia.
Qed.

(* The unsigned range is [0, 2^w - 1]. *)
Lemma urange : forall w z, (1 <= w)%nat -> tin_range w false z <-> 0 <= z <= 2 ^ Z.of_nat w - 1.
Proof. intros w z Hw. rewrite tin_range_machine by exact Hw. unfold in_range, min_int, max_int. tauto. Qed.

(* A quotient by a positive divisor lies between 0 and the dividend. *)
Lemma quot_pos_between : forall x d, 0 < d ->
  (0 <= x -> 0 <= Z.quot x d <= x) /\ (x <= 0 -> x <= Z.quot x d <= 0).
Proof.
  intros x d Hd. pose proof (quot_abs_bound x d ltac:(lia)) as Hb.
  assert (Ha : Z.abs (Z.quot x d) <= Z.abs x) by nia.
  split; intros Hx.
  - pose proof (Z.quot_pos x d Hx Hd). lia.
  - rewrite <- (Z.opp_involutive x), (Z.quot_opp_l (- x) d) by lia.
    pose proof (Z.quot_pos (- x) d ltac:(lia) Hd).
    rewrite <- (Z.opp_involutive x), (Z.quot_opp_l (- x) d) in Ha by lia. lia.
Qed.

(* So it is a value of the dividend's type, which does not wrap it. *)
Lemma quot_pos_value : forall w s x d, tin_range w s x -> 0 < d ->
  twrap w s (Z.quot x d) = Z.quot x d.
Proof.
  intros w s x d Hx Hd. apply twrap_small. destruct w as [|w']; [exact I|].
  pose proof (range_has_zero (S w') s ltac:(lia)) as H0.
  destruct (quot_pos_between x d Hd) as [Hp Hn].
  unfold tin_range, in_range in *. destruct (Z.le_ge_cases 0 x) as [Hx0|Hx0];
    [specialize (Hp Hx0)|specialize (Hn ltac:(lia))]; lia.
Qed.

(* A machine wrap keeps the residue modulo 2^w, and depends only on it. *)
Lemma wrap_mod : forall w s z, wrap w s z mod modulus w = z mod modulus w.
Proof.
  intros w s z. assert (Hm : 0 < modulus w) by (apply Z.pow_pos_nonneg; lia).
  unfold wrap. cbv zeta. destruct (s && (max_int w s <? z mod modulus w)).
  - replace (z mod modulus w - modulus w) with (z mod modulus w + (-1) * modulus w) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
  - apply Z.mod_mod. lia.
Qed.

Lemma wrap_congr : forall w s a b, a mod modulus w = b mod modulus w -> wrap w s a = wrap w s b.
Proof. intros w s a b H. unfold wrap. cbv zeta. rewrite H. reflexivity. Qed.

(* x / d * d + x % d = x through the type's wraps, at every divisor. *)
Lemma quot_rem_wrap : forall w s x d, tin_range w s x ->
  twrap w s (twrap w s ((if d =? 0 then 0 else twrap w s (Z.quot x d)) * d)
    + (if d =? 0 then x else Z.rem x d)) = x.
Proof.
  intros w s x d Hx. destruct (Z.eqb_spec d 0) as [->|Hd].
  - rewrite Z.mul_0_r, (twrap_small w s 0 (trange_has_zero w s)), Z.add_0_l.
    apply twrap_small. exact Hx.
  - pose proof (Z.quot_rem' x d) as Hqr. destruct w as [|w'].
    + cbn [twrap]. lia.
    + cbn [twrap].
      assert (Hm : modulus (S w') <> 0) by (unfold modulus; apply Z.pow_nonzero; lia).
      transitivity (wrap (S w') s x); [apply wrap_congr|apply wrap_small; [lia|exact Hx]].
      rewrite <- Z.add_mod_idemp_l, wrap_mod, <- Z.mul_mod_idemp_l, wrap_mod, Z.mul_mod_idemp_l,
        Z.add_mod_idemp_l by exact Hm.
      f_equal. lia.
Qed.

(* x % x = 0 at every x: the total remainder of 0 by 0 is the dividend. *)
Lemma rem_self_value : forall x, (if x =? 0 then x else Z.rem x x) = 0.
Proof.
  intros x. destruct (Z.eqb_spec x 0) as [->|Hx]; [reflexivity|]. apply Z.rem_same. exact Hx.
Qed.

(* 1 is a value of every integer type but the signed one of width 1. *)
Lemma one_in_range : forall w s, negb (s && Nat.eqb w 1) = true -> tin_range w s 1.
Proof.
  intros w s Hn. destruct w as [|w']; [exact I|].
  assert (Hw : (1 <= S w')%nat) by lia. destruct s.
  - apply (tin_range_machine _ _ _ Hw). apply (proj2 (srange _ _ Hw)).
    destruct w' as [|w'']; [cbn in Hn; discriminate Hn|].
    assert (H2 : 2 ^ 1 <= 2 ^ (Z.of_nat (S (S w'')) - 1)) by (apply Z.pow_le_mono_r; lia).
    change (2 ^ 1) with 2 in H2. lia.
  - apply (proj2 (urange _ _ Hw)).
    assert (H2 : 2 ^ 1 <= 2 ^ Z.of_nat (S w')) by (apply Z.pow_le_mono_r; lia).
    change (2 ^ 1) with 2 in H2. lia.
Qed.

(* x / x = 1 where x is not 0 and the type has 1, which the quotient does
   not wrap. *)
Lemma quot_self_value : forall w s x, negb (s && Nat.eqb w 1) = true -> x <> 0 ->
  (if x =? 0 then 0 else twrap w s (Z.quot x x)) = 1.
Proof.
  intros w s x Hn Hx. destruct (Z.eqb_spec x 0) as [E|_]; [contradiction|].
  rewrite Z.quot_same by exact Hx. apply twrap_small. apply one_in_range. exact Hn.
Qed.

Section Sound.

Variable Abs : Type.
Variable I : interp Abs.

Ltac istep :=
  cbn [holds dom];
  repeat match goal with
         | |- forall v, (exists z, v = VZ z /\ _) -> _ =>
             let z := fresh "n" in let Hz := fresh "Hn" in intros ? [z [-> Hz]]
         | |- _ -> _ => intro
         end;
  cbn [eval nth map prim_eval zv] in *;
  repeat match goal with
         | H : b2v _ _ = VZ 1 |- _ => apply ib2v_1 in H
         | H : b2v _ _ = VZ 0 |- _ => apply ib2v_0 in H
         end.

(* The quotient of a value of the type by a divisor other than zero, where it
   does not wrap. *)
Lemma quot_value : forall w x d, (1 <= w)%nat -> in_range w true x -> d <> 0 ->
  (x <> min_int w true \/ d <> -1) -> twrap w true (Z.quot x d) = Z.quot x d.
Proof.
  intros w x d Hw Hx Hd Hor. apply twrap_small. apply tin_range_machine; [exact Hw|].
  apply quot_in_range; assumption.
Qed.

(* The quotient of a dividend not negative by a positive divisor is the
   floor quotient, and grows no larger as the divisor grows. *)
Lemma quot_antitone_nonneg : forall x d e, 0 <= x -> 0 < d -> d <= e -> Z.quot x e <= Z.quot x d.
Proof.
  intros x d e Hx Hd He. rewrite !Z.quot_div_nonneg by lia.
  apply Z.div_le_compat_l; lia.
Qed.

Lemma quot_antitone_nonpos : forall x d e, x <= 0 -> 0 < d -> d <= e -> Z.quot x d <= Z.quot x e.
Proof.
  intros x d e Hx Hd He.
  rewrite <- (Z.opp_involutive x), (Z.quot_opp_l (- x) d), (Z.quot_opp_l (- x) e) by lia.
  pose proof (quot_antitone_nonneg (- x) d e ltac:(lia) Hd He). lia.
Qed.

Theorem int_row_sound : forall k ts P rho,
  int_row k ts = Some P -> holds Abs I rho P.
Proof.
  intros k ts P rho E.
  destruct k as [|[|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]];
    destruct ts as [|[w s| | |F] [|? ?]]; try destruct s; cbn in E; try discriminate;
    match type of E with (if ?c then _ else _) = _ => destruct c eqn:Hw; [|discriminate] end;
    injection E as <-;
    unfold iall3, iall2, ip, sall3, sall2, slit, sp, is1, is0; istep;
    try (apply int_ok_width in Hw;
      repeat match goal with H : tin_range w true _ |- _ => apply (tin_range_machine _ _ _ Hw) in H end;
      pose proof (half_pos w Hw) as Hh).
  - (* 0 *) apply ib2v_1, fits_machine; [exact Hw|]. apply Z.eqb_neq in H.
    destruct (Z.eqb_spec n0 0) as [->|Hd]; [apply (proj2 (srange _ _ Hw)); lia|].
    rewrite quot_value by (try left; assumption). apply mul_quot_in_range; assumption.
  - (* 1 *) apply ib2v_1, fits_machine; [exact Hw|]. apply Z.eqb_neq in H.
    destruct (Z.eqb_spec n0 0) as [->|Hd]; [apply (proj2 (srange _ _ Hw)); lia|].
    rewrite quot_value by (try right; assumption). apply mul_quot_in_range; assumption.
  - (* 2 *) apply ib2v_1, fits_machine; [exact Hw|].
    apply Z.leb_le in H. apply Z.leb_le in H0. apply fits_machine in H1; [|exact Hw].
    apply (proj1 (srange _ _ Hw)) in H1. apply (proj2 (srange _ _ Hw)).
    destruct (Z.le_ge_cases 0 n1); nia.
  - (* 3 *) apply ib2v_1, fits_machine; [exact Hw|].
    apply Z.leb_le in H. apply Z.leb_le in H0. apply fits_machine in H1; [|exact Hw].
    apply (proj1 (srange _ _ Hw)) in H1. apply (proj2 (srange _ _ Hw)).
    destruct (Z.le_ge_cases 0 n1); nia.
  - (* 4 *) apply ib2v_1, Z.leb_le.
    apply Z.leb_le in H. apply Z.ltb_lt in H0. apply Z.leb_le in H1.
    destruct (Z.eqb_spec n1 0) as [|_]; [lia|]. destruct (Z.eqb_spec n0 0) as [|_]; [lia|].
    rewrite !(quot_pos_value w true n) by (first [assumption | lia]).
    apply quot_antitone_nonneg; assumption.
  - (* 5 *) apply ib2v_1, Z.leb_le.
    apply Z.leb_le in H. apply Z.ltb_lt in H0. apply Z.leb_le in H1.
    destruct (Z.eqb_spec n1 0) as [|_]; [lia|]. destruct (Z.eqb_spec n0 0) as [|_]; [lia|].
    rewrite !(quot_pos_value w true n) by (first [assumption | lia]).
    apply quot_antitone_nonpos; assumption.
  - (* 6 *) apply ib2v_1, tin_rangeb_iff.
    destruct (Z.eqb_spec n0 0) as [->|Hd]; [rewrite Z.mul_0_r; apply trange_has_zero|].
    pose proof (proj1 (urange w n0 Hw) Hn0) as R0.
    rewrite (quot_pos_value w false n n0 Hn) by lia.
    apply (proj1 (urange w n Hw)) in Hn. apply (urange w _ Hw).
    pose proof (Z.mul_quot_le n n0 ltac:(lia) Hd). lia.
  - (* 7 *) apply ib2v_1, tin_rangeb_iff. apply Z.leb_le in H. apply tin_rangeb_iff in H0.
    apply (urange w _ Hw) in Hn, Hn0, Hn1, H0. apply (urange w _ Hw). nia.
  - (* 8 *) apply ib2v_1, Z.leb_le. apply Z.ltb_lt in H. apply Z.leb_le in H0.
    destruct (Z.eqb_spec n1 0) as [|_]; [lia|]. destruct (Z.eqb_spec n0 0) as [|_]; [lia|].
    rewrite !(quot_pos_value w false n) by (first [assumption | lia]).
    apply quot_antitone_nonneg; [apply (urange w _ Hw) in Hn; lia | assumption | assumption].
  - (* 9 *) f_equal. apply quot_rem_wrap. assumption.
  - (* 9 *) f_equal. apply quot_rem_wrap. assumption.
  - (* 10 *) f_equal. apply rem_self_value.
  - (* 10 *) f_equal. apply rem_self_value.
  - (* 11 *) f_equal. apply Z.eqb_neq in H.
    assert (Hc : int_ty_ok w true && negb (true && Nat.eqb w 1) = true) by exact Hw.
    apply andb_prop in Hc. apply (quot_self_value w true); [exact (proj2 Hc)|exact H].
  - (* 11 *) f_equal. apply Z.eqb_neq in H.
    assert (Hc : int_ty_ok w false && negb (false && Nat.eqb w 1) = true) by exact Hw.
    apply andb_prop in Hc. apply (quot_self_value w false); [exact (proj2 Hc)|exact H].
Qed.

End Sound.
