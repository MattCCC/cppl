(* The float lemma table (RFC 0030, KERNEL.md 11). float_fact(k, ts) concludes
   row k of the table at the types ts. Each row is a closed proposition of the
   core, and each is proven true in every interpretation from the theorem of
   FloatOps.v it transcribes (float_row_sound), so the rule adds no assumption.
   A row is added only with its proof. *)

From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing.
From CppL Require FloatRound FloatOps FloatEncode.

Open Scope Z_scope.

Definition f1 (o : fop) (F : fmt) (a : term) : term := FPrim o (TFloat F) [a].
Definition f2 (o : fop) (F : fmt) (a b : term) : term := FPrim o (TFloat F) [a; b].
Definition is1 (t : term) : prop := PEq u1 t (Lit 1 false 1).
Definition is0 (t : term) : prop := PEq u1 t (Lit 1 false 0).
Definition all1 (F : fmt) (P : prop) : prop := PAll (TFloat F) P.
Definition all2 (F : fmt) (P : prop) : prop := PAll (TFloat F) (PAll (TFloat F) P).
Definition all3 (F : fmt) (P : prop) : prop := PAll (TFloat F) (PAll (TFloat F) (PAll (TFloat F) P)).

(* The encodings of -0 and 1, and the precision, of each format. +0 is 0. *)
Definition nzero_bits (F : fmt) : Z :=
  match F with Binary32 => 2147483648 | Binary64 => 9223372036854775808 end.
Definition one_bits (F : fmt) : Z :=
  match F with Binary32 => 1065353216 | Binary64 => 4607182418800017408 end.
Definition prec_nat (F : fmt) : nat := match F with Binary32 => 24 | Binary64 => 53 end.

(* Under binders, the outermost bound float is x and the innermost z: with two
   binders x is #1 and y #0, with three x is #2, y #1 and z #0. *)
Definition float_row (k : nat) (ts : list ty) : option prop :=
  match k, ts with
  (* fadd_comm, fmul_comm: x + y = y + x, x * y = y * x *)
  | 0%nat, [TFloat F] => Some (all2 F (PEq (TFloat F) (f2 FAdd F (Var 1) (Var 0)) (f2 FAdd F (Var 0) (Var 1))))
  | 1%nat, [TFloat F] => Some (all2 F (PEq (TFloat F) (f2 FMul F (Var 1) (Var 0)) (f2 FMul F (Var 0) (Var 1))))
  (* fadd_nan_l, fadd_nan_r, fmul_nan_l, fmul_nan_r, fdiv_nan_l, fdiv_nan_r:
     a NaN operand gives a NaN *)
  | 2%nat, [TFloat F] =>
      Some (all2 F (PImp (is1 (f1 IsNan F (Var 1))) (is1 (f1 IsNan F (f2 FAdd F (Var 1) (Var 0))))))
  | 3%nat, [TFloat F] =>
      Some (all2 F (PImp (is1 (f1 IsNan F (Var 0))) (is1 (f1 IsNan F (f2 FAdd F (Var 1) (Var 0))))))
  | 4%nat, [TFloat F] =>
      Some (all2 F (PImp (is1 (f1 IsNan F (Var 1))) (is1 (f1 IsNan F (f2 FMul F (Var 1) (Var 0))))))
  | 5%nat, [TFloat F] =>
      Some (all2 F (PImp (is1 (f1 IsNan F (Var 0))) (is1 (f1 IsNan F (f2 FMul F (Var 1) (Var 0))))))
  | 6%nat, [TFloat F] =>
      Some (all2 F (PImp (is1 (f1 IsNan F (Var 1))) (is1 (f1 IsNan F (f2 FDiv F (Var 1) (Var 0))))))
  | 7%nat, [TFloat F] =>
      Some (all2 F (PImp (is1 (f1 IsNan F (Var 0))) (is1 (f1 IsNan F (f2 FDiv F (Var 1) (Var 0))))))
  (* fadd_finite_not_nan, fmul_finite_not_nan: finite operands give no NaN *)
  | 8%nat, [TFloat F] =>
      Some (all2 F (PImp (is1 (f1 IsFinite F (Var 1))) (PImp (is1 (f1 IsFinite F (Var 0)))
              (is0 (f1 IsNan F (f2 FAdd F (Var 1) (Var 0)))))))
  | 9%nat, [TFloat F] =>
      Some (all2 F (PImp (is1 (f1 IsFinite F (Var 1))) (PImp (is1 (f1 IsFinite F (Var 0)))
              (is0 (f1 IsNan F (f2 FMul F (Var 1) (Var 0)))))))
  (* fdiv_finite_not_nan: nor does a finite value over a finite nonzero one *)
  | 10%nat, [TFloat F] =>
      Some (all2 F (PImp (is1 (f1 IsFinite F (Var 1))) (PImp (is1 (f1 IsFinite F (Var 0)))
              (PImp (is0 (f2 FEq F (Var 0) (FLit F 0))) (is0 (f1 IsNan F (f2 FDiv F (Var 1) (Var 0))))))))
  (* fmul_one_r: x * 1 = x for finite x *)
  | 11%nat, [TFloat F] =>
      Some (all1 F (PImp (is1 (f1 IsFinite F (Var 0)))
              (PEq (TFloat F) (f2 FMul F (Var 0) (FLit F (one_bits F))) (Var 0))))
  (* fadd_zero_r: x + 0 = x for finite nonzero x *)
  | 12%nat, [TFloat F] =>
      Some (all1 F (PImp (is1 (f1 IsFinite F (Var 0))) (PImp (is0 (f2 FEq F (Var 0) (FLit F 0)))
              (PEq (TFloat F) (f2 FAdd F (Var 0) (FLit F 0)) (Var 0)))))
  (* fadd_monotone: x <= y gives x + z <= y + z, all finite *)
  | 13%nat, [TFloat F] =>
      Some (all3 F (PImp (is1 (f1 IsFinite F (Var 2))) (PImp (is1 (f1 IsFinite F (Var 1)))
              (PImp (is1 (f1 IsFinite F (Var 0))) (PImp (is1 (f2 FLe F (Var 2) (Var 1)))
                (is1 (f2 FLe F (f2 FAdd F (Var 2) (Var 0)) (f2 FAdd F (Var 1) (Var 0)))))))))
  (* fmul_monotone: x <= y gives x * z <= y * z, all finite and 0 <= z *)
  | 14%nat, [TFloat F] =>
      Some (all3 F (PImp (is1 (f1 IsFinite F (Var 2))) (PImp (is1 (f1 IsFinite F (Var 1)))
              (PImp (is1 (f1 IsFinite F (Var 0))) (PImp (is1 (f2 FLe F (FLit F 0) (Var 0)))
                (PImp (is1 (f2 FLe F (Var 2) (Var 1)))
                  (is1 (f2 FLe F (f2 FMul F (Var 2) (Var 0)) (f2 FMul F (Var 1) (Var 0))))))))))
  (* of_int_monotone: m <= n gives fof_int(m) <= fof_int(n), m and n of T *)
  | 15%nat, [TFloat F; TInt w s] =>
      if int_ty_ok w s then
        Some (PAll (TInt w s) (PAll (TInt w s) (PImp (is1 (Prim OLe w s [Var 1; Var 0]))
                (is1 (f2 FLe F (f1 FOfInt F (Var 1)) (f1 FOfInt F (Var 0)))))))
      else None
  (* of_int_exact: an integer of a machine type of at most prec bits converts
     exactly, so truncating it back gives it again *)
  | 16%nat, [TFloat F; TInt w s] =>
      if int_ok w && Nat.leb w (prec_nat F) then
        Some (PAll (TInt w s) (PEq (TInt w s) (FPrim FTrunc (TInt w s) [f1 FOfInt F (Var 0)]) (Var 0)))
      else None
  (* flt_irrefl, flt_trans, fle_total *)
  | 17%nat, [TFloat F] => Some (all1 F (is0 (f2 FLt F (Var 0) (Var 0))))
  | 18%nat, [TFloat F] =>
      Some (all3 F (PImp (is1 (f2 FLt F (Var 2) (Var 1))) (PImp (is1 (f2 FLt F (Var 1) (Var 0)))
              (is1 (f2 FLt F (Var 2) (Var 0))))))
  | 19%nat, [TFloat F] =>
      Some (all2 F (PImp (is0 (f1 IsNan F (Var 1))) (PImp (is0 (f1 IsNan F (Var 0)))
              (POr (is1 (f2 FLe F (Var 1) (Var 0))) (is1 (f2 FLe F (Var 0) (Var 1)))))))
  (* feq_nan_l, feq_nan_r: NaN is equal to nothing; feq_zeros: 0 == -0 *)
  | 20%nat, [TFloat F] => Some (all2 F (PImp (is1 (f1 IsNan F (Var 1))) (is0 (f2 FEq F (Var 1) (Var 0)))))
  | 21%nat, [TFloat F] => Some (all2 F (PImp (is1 (f1 IsNan F (Var 0))) (is0 (f2 FEq F (Var 1) (Var 0)))))
  | 22%nat, [TFloat F] => Some (is1 (f2 FEq F (FLit F 0) (FLit F (nzero_bits F))))
  | _, _ => None
  end.

(* ------------------------------------------------------------------------ *)
(* Soundness.                                                                *)

Lemma b2v_1 Abs b : b2v Abs b = VZ 1 <-> b = true.
Proof. destruct b; split; intros H; try discriminate; reflexivity. Qed.

Lemma b2v_0 Abs b : b2v Abs b = VZ 0 <-> b = false.
Proof. destruct b; split; intros H; try discriminate; reflexivity. Qed.

Lemma nan_eq x : FloatOps.is_nan x = true -> x = FloatOps.FNaN.
Proof. destruct x; cbn; congruence. Qed.

Lemma decode_pzero F : FloatEncode.decode (fformat F) 0 = FloatOps.FZero false.
Proof. destruct F; vm_compute; reflexivity. Qed.

Lemma decode_nzero F : FloatEncode.decode (fformat F) (nzero_bits F) = FloatOps.FZero true.
Proof. destruct F; vm_compute; reflexivity. Qed.

Lemma decode_one F : FloatEncode.decode (fformat F) (one_bits F) = FloatOps.one (fformat F).
Proof. destruct F; vm_compute; reflexivity. Qed.

Lemma one_representable F :
  FloatRound.representable (fformat F) (2 ^ (- FloatRound.emin (fformat F))).
Proof. destruct F; apply (proj1 (FloatRound.representableb_spec _ _)); vm_compute; reflexivity. Qed.

Lemma prec_fformat F : FloatRound.prec (fformat F) = Z.of_nat (prec_nat F).
Proof. destruct F; reflexivity. Qed.

Lemma emin_gmax F : - FloatRound.emin (fformat F) <= FloatRound.gmax (fformat F).
Proof. destruct F; cbn; lia. Qed.

(* A finite value not equal to 0 is a nonzero finite value. *)
Lemma finite_nonzero x :
  FloatOps.is_finite x = true -> FloatOps.feq x (FloatOps.FZero false) = false ->
  exists w, x = FloatOps.FFin w.
Proof.
  destruct x as [s|s| |w]; cbn; intros Hf He; try discriminate; eauto.
Qed.

Lemma fle_zero_units z :
  FloatOps.is_finite z = true -> FloatOps.fle (FloatOps.FZero false) z = true -> 0 <= FloatOps.units z.
Proof.
  destruct z as [s|s| |w]; intros Hf Hle; cbn in Hf; try discriminate; cbn [FloatOps.units]; try lia.
  unfold FloatOps.fle in Hle. cbn in Hle. destruct w; try discriminate; lia.
Qed.

Lemma trunc_of_int F n :
  Z.abs n < 2 ^ FloatRound.prec (fformat F) ->
  FloatOps.trunc (fformat F) (FloatOps.of_int (fformat F) n) = n.
Proof.
  intros Hn. set (f := fformat F).
  pose proof (FloatRound.pow2_pos (- FloatRound.emin f) ltac:(pose proof (FloatRound.emin_le_0 f); lia)) as Hu.
  destruct (Z.eq_dec n 0) as [->|Hn0].
  - unfold FloatOps.of_int, FloatOps.of_int_outcome, FloatOps.eval, FloatOps.round. cbn. reflexivity.
  - rewrite (FloatOps.of_int_exact f n Hn0 Hn (emin_gmax F)).
    unfold FloatOps.trunc. cbn [FloatOps.units].
    rewrite Z.abs_mul, (Z.abs_eq (2 ^ _)) by lia. rewrite Z.div_mul by lia.
    rewrite Z.sgn_mul, (Z.sgn_pos (2 ^ _)) by lia.
    destruct (Z.ltb_spec n 0).
    + rewrite Z.sgn_neg, Z.abs_neq by lia. lia.
    + rewrite Z.sgn_pos, Z.abs_eq by lia. lia.
Qed.

Lemma range_prec F w s n :
  (1 <= w)%nat -> (w <= prec_nat F)%nat -> in_range w s n -> Z.abs n < 2 ^ FloatRound.prec (fformat F).
Proof.
  intros Hw Hp Hr. rewrite prec_fformat. unfold in_range, min_int, max_int in Hr.
  assert (Hle : 2 ^ Z.of_nat w <= 2 ^ Z.of_nat (prec_nat F)) by (apply Z.pow_le_mono_r; lia).
  assert (Hs : 2 ^ Z.of_nat w = 2 * 2 ^ (Z.of_nat w - 1)).
  { rewrite <- Z.pow_succ_r by lia. f_equal. lia. }
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat w - 1) ltac:(lia) ltac:(lia)).
  destruct s; lia.
Qed.

Section Sound.

Variable Abs : Type.
Variable I : interp Abs.

Ltac fstep :=
  cbn [holds dom];
  repeat match goal with
         | |- forall v, (exists x, v = VF _ x /\ _) -> _ =>
             let x := fresh "x" in let Hx := fresh "Hx" in intros ? [x [-> Hx]]
         | |- forall v, (exists z, v = VZ z /\ _) -> _ =>
             let z := fresh "n" in let Hz := fresh "Hn" in intros ? [z [-> Hz]]
         | |- _ -> _ => intro
         end;
  cbn [eval nth map fprim_eval prim_eval fv vfmt zv] in *;
  repeat match goal with
         | H : b2v _ _ = VZ 1 |- _ => apply b2v_1 in H
         | H : b2v _ _ = VZ 0 |- _ => apply b2v_0 in H
         end;
  rewrite ?decode_pzero, ?decode_nzero, ?decode_one in *.

Ltac nan_left :=
  match goal with H : FloatOps.is_nan ?y = true |- _ => rewrite (nan_eq y H) end.

Ltac nonzero :=
  match goal with
  | H : FloatOps.feq ?y (FloatOps.FZero false) = false, H' : FloatOps.is_finite ?y = true |- _ =>
      let w := fresh "w" in destruct (finite_nonzero y H' H) as [w ->]
  end.

Theorem float_row_sound : forall k ts P rho,
  float_row k ts = Some P -> holds Abs I rho P.
Proof.
  intros k ts P rho E.
  destruct k as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]]]]]]]]]]]]];
    destruct ts as [|[w0 s0| | |F] [|[w s| | |F2] [|? ?]]]; cbn in E; try discriminate;
    try (match type of E with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end);
    injection E as <-; unfold all1, all2, all3, f1, f2, is1, is0; fstep.
  - (* 0 *) f_equal. apply FloatOps.fadd_comm.
  - (* 1 *) f_equal. apply FloatOps.fmul_comm.
  - (* 2 *) apply b2v_1. nan_left. rewrite FloatOps.fadd_nan_l. reflexivity.
  - (* 3 *) apply b2v_1. nan_left. rewrite FloatOps.fadd_nan_r. reflexivity.
  - (* 4 *) apply b2v_1. nan_left. rewrite FloatOps.fmul_nan_l. reflexivity.
  - (* 5 *) apply b2v_1. nan_left. rewrite FloatOps.fmul_nan_r. reflexivity.
  - (* 6 *) apply b2v_1. nan_left. rewrite FloatOps.fdiv_nan_l. reflexivity.
  - (* 7 *) apply b2v_1. nan_left. rewrite FloatOps.fdiv_nan_r. reflexivity.
  - (* 8 *) apply b2v_0. apply FloatOps.fadd_finite_not_nan; assumption.
  - (* 9 *) apply b2v_0. apply FloatOps.fmul_finite_not_nan; assumption.
  - (* 10 *) apply b2v_0. nonzero. apply FloatOps.fdiv_finite_not_nan. assumption.
  - (* 11 *) f_equal. apply FloatOps.fmul_one_r; [apply one_representable | assumption | assumption].
  - (* 12 *) f_equal. nonzero. apply FloatOps.fadd_zero_r. assumption.
  - (* 13 *) apply b2v_1. apply FloatOps.fadd_monotone; assumption.
  - (* 14 *) apply b2v_1. apply FloatOps.fmul_monotone; try assumption.
    apply fle_zero_units; assumption.
  - (* 15 *) apply b2v_1. apply FloatOps.of_int_monotone. apply Z.leb_le. assumption.
  - (* 16 *) apply andb_true_iff in Hc as [Hw Hp]. apply Nat.leb_le in Hp.
    pose proof (int_ok_width w Hw) as Hw1.
    match goal with Hr : tin_range w s ?z |- _ =>
      apply tin_range_machine in Hr; [|exact Hw1];
      rewrite trunc_of_int by (apply (range_prec F w s); assumption);
      rewrite twrap_small; [reflexivity|]; apply tin_range_machine; assumption
    end.
  - (* 17 *) apply b2v_0. apply FloatOps.flt_irrefl.
  - (* 18 *) apply b2v_1. eapply FloatOps.flt_trans; eassumption.
  - (* 19 *) match goal with H1 : FloatOps.is_nan ?a = false, H2 : FloatOps.is_nan ?b = false |- _ =>
      destruct (FloatOps.fle_total a b H1 H2) as [L|L]
    end; first [left; apply b2v_1; exact L | right; apply b2v_1; exact L].
  - (* 20 *) apply b2v_0. nan_left. first [apply FloatOps.feq_nan_l | apply FloatOps.feq_nan_r].
  - (* 21 *) apply b2v_0. nan_left. first [apply FloatOps.feq_nan_l | apply FloatOps.feq_nan_r].
  - (* 22 *) apply b2v_1. apply FloatOps.feq_zeros.
Qed.

End Sound.
