(* The floating primitives run from the source of kernel/src/floating.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import FloatRound.
From CppL Require FloatOps FloatEncode FloatCell FloatKernel Semantics.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelLogic NativeKernelTypes.
From CppL Require Export NativeKernelFloatingFinite.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
Unset Lia Cache.

(* The primitives. *)
Lemma kadd_spec : forall refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::kadd") [a; b; c]) M k (yields (V_result (FloatKernel.kadd (model F) x y))) nothing.
Proof.
  intros refuse a b c F x y M k B A1 A2 A3 X Y. pose proof (FloatKernel.operand_view (model F) x) as Ox.
  pose proof (FloatKernel.operand_view (model F) y) as Oy.
  pose proof (FloatKernel.fields_range (model F) x) as (Ex & Tx & _). pose proof (FloatKernel.fields_range (model F) y) as (Ey & Ty & _).
  destruct (FloatKernel.classify (model F) x) eqn:Cx, (FloatKernel.classify (model F) y) eqn:Cy;
    try specialize (Ox eq_refl); try specialize (Oy eq_refl).
  all: try pose proof (kadd_fin_range F (FloatKernel.fsign (model F) x) _ _ (FloatKernel.fsign (model F) y) _ _ Ox Oy) as Rk.
  all: destruct F; numerals; enter; repeat bind; drive.
  all: leaf; unfold FloatKernel.kadd; finish_mods; model_side.
Qed.
#[export] Hint Resolve kadd_spec : kernel_specs.

(* For binary32 the words of the format only: from 2^64 - 2^31 on, the source's x + span wraps. *)
Lemma kneg_spec : forall refuse a b F x M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 * FloatEncode.span (model F))%Z ->
  pure (kernel refuse (here "floating::kneg") [a; b]) M k (yields (V_result (FloatKernel.kneg (model F) x))) nothing.
Proof.
  intros refuse a b F x M k B A1 A2 X. pose proof (FloatEncode.span_pos (model F)).
  assert (S : (FloatKernel.fsign (model F) x = true -> FloatEncode.span (model F) <= x)%Z /\
              (FloatKernel.fsign (model F) x = false -> x < FloatEncode.span (model F))%Z).
  { unfold FloatKernel.fsign. split; intro E; [apply Z.eqb_eq in E | apply Z.eqb_neq in E]; Z.div_mod_to_equations; nia. }
  destruct (FloatKernel.fsign (model F) x) eqn:Sg; [apply proj1 in S | apply proj2 in S]; specialize (S eq_refl).
  all: destruct (FloatKernel.classify (model F) x) eqn:Cx.
  all: destruct F; numbers; numerals; enter; repeat bind; drive.
  all: leaf; unfold FloatKernel.kneg; model_side.
Qed.
#[export] Hint Resolve kneg_spec : kernel_specs.

Lemma kneg_range : forall f x, (0 <= x < 2 * FloatEncode.span f)%Z -> (0 <= FloatKernel.kneg f x < 2 * FloatEncode.span f)%Z.
Proof.
  intros f x X. pose proof (FloatEncode.span_pos f). unfold FloatKernel.kneg, FloatKernel.fsign.
  destruct (FloatKernel.classify f x); [lia | | |];
    destruct (Z.eqb_spec (x / FloatEncode.span f) 1) as [E|E]; Z.div_mod_to_equations; nia.
Qed.

Lemma ksub_spec : forall refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 * FloatEncode.span (model F))%Z ->
  pure (kernel refuse (here "floating::ksub") [a; b; c]) M k (yields (V_result (FloatKernel.ksub (model F) x y))) nothing.
Proof.
  intros refuse a b c F x y M k B A1 A2 A3 X Y. pose proof (kneg_range (model F) y Y) as R.
  destruct F; numbers; numerals; enter; repeat bind; drive.
  all: leaf; reflexivity.
Qed.
#[export] Hint Resolve ksub_spec : kernel_specs.

Lemma kmul_spec : forall refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::kmul") [a; b; c]) M k (yields (V_result (FloatKernel.kmul (model F) x y))) nothing.
Proof.
  intros refuse a b c F x y M k B A1 A2 A3 X Y. pose proof (FloatKernel.operand_view (model F) x) as Ox.
  pose proof (FloatKernel.operand_view (model F) y) as Oy.
  destruct (FloatKernel.classify (model F) x) eqn:Cx, (FloatKernel.classify (model F) y) eqn:Cy;
    try specialize (Ox eq_refl); try specialize (Oy eq_refl).
  all: try pose proof (kmul_fin_range F (FloatKernel.fsign (model F) x) _ _ (FloatKernel.fsign (model F) y) _ _ Ox Oy) as Rk.
  all: destruct F; numerals; enter; repeat bind; drive.
  all: leaf; unfold FloatKernel.kmul; finish_mods; model_side.
Qed.
#[export] Hint Resolve kmul_spec : kernel_specs.

Lemma kdiv_spec : forall refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::kdiv") [a; b; c]) M k (yields (V_result (FloatKernel.kdiv (model F) x y)))
    only_allocation.
Proof.
  intros refuse a b c F x y M k B A1 A2 A3 X Y. pose proof (FloatKernel.operand_view (model F) x) as Ox.
  pose proof (FloatKernel.operand_view (model F) y) as Oy.
  destruct (FloatKernel.classify (model F) x) eqn:Cx, (FloatKernel.classify (model F) y) eqn:Cy;
    try specialize (Ox eq_refl); try specialize (Oy eq_refl).
  all: try pose proof (kdiv_fin_range F (FloatKernel.fsign (model F) x) _ _ (FloatKernel.fsign (model F) y) _ _ Ox Oy) as Rk.
  all: destruct F; numerals; enter; repeat bind; drive.
  all: leaf; unfold FloatKernel.kdiv; finish_mods; model_side.
Qed.
#[export] Hint Resolve kdiv_spec : kernel_specs.

Lemma kof_int_spec : forall refuse a b F z M k,
  below k M -> gives M a (V_fmt F) -> gives M b (V_wide z) -> fits_wide z ->
  pure (kernel refuse (here "floating::kof_int") [a; b]) M k (yields (V_result (FloatKernel.kof_int (model F) z))) nothing.
Proof.
  intros refuse a b F z M k B A1 A2 R. pose proof (kof_int_range F z R) as Rk.
  destruct F; numerals; enter; repeat bind; drive.
  all: leaf; reflexivity.
Qed.
#[export] Hint Resolve kof_int_spec : kernel_specs.

Lemma kconvert_spec : forall refuse a b c G F x M k,
  below k M -> gives M a (V_fmt G) -> gives M b (V_fmt F) -> gives M c (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::kconvert") [a; b; c]) M k
    (yields (V_result (FloatKernel.kconvert (model G) (model F) x))) nothing.
Proof.
  intros refuse a b c G F x M k B A1 A2 A3 X. pose proof (FloatKernel.operand_view (model G) x) as Ox.
  destruct (FloatKernel.classify (model G) x) eqn:Cx; try specialize (Ox eq_refl).
  all: try pose proof (kconvert_fin_range G F (FloatKernel.fsign (model G) x) _ _ Ox) as Rk.
  all: destruct G, F; numerals; enter; repeat bind; drive.
  all: leaf; unfold FloatKernel.kconvert; finish_mods; model_side.
Qed.
#[export] Hint Resolve kconvert_spec : kernel_specs.

Lemma kcompare_spec : forall refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::kcompare") [a; b; c]) M k
    (yields (VOpt ROrder (option_map VOrder (FloatKernel.kcompare (model F) x y)))) nothing.
Proof.
  intros refuse a b c F x y M k B A1 A2 A3 X Y.
  assert (K : forall f z, (0 <= z < 2 ^ 64)%Z -> (- 2 ^ 64 < FloatKernel.key f z < 2 ^ 64)%Z).
  { intros f z Z. pose proof (FloatEncode.span_pos f). pose proof (Z.mod_pos_bound z (FloatEncode.span f) ltac:(lia)).
    pose proof (Z.mod_le z (FloatEncode.span f) ltac:(lia) ltac:(lia)).
    unfold FloatKernel.key. destruct (FloatKernel.fsign f z); cbn [FloatKernel.signed]; lia. }
  pose proof (K (model F) x X) as Kx. pose proof (K (model F) y Y) as Ky. clear K.
  destruct (FloatKernel.classify (model F) x) eqn:Cx, (FloatKernel.classify (model F) y) eqn:Cy.
  all: destruct F; numerals; enter; repeat bind; drive.
  all: leaf; unfold FloatKernel.kcompare; model_side.
Qed.
#[export] Hint Resolve kcompare_spec : kernel_specs.

Lemma ksignbit_spec : forall refuse a b F x M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::ksignbit") [a; b]) M k (yields (VBool (FloatKernel.ksignbit (model F) x))) nothing.
Proof.
  intros refuse a b F x M k B A1 A2 X.
  destruct (FloatKernel.classify (model F) x) eqn:Cx.
  all: destruct F; numerals; enter; repeat bind; drive.
  all: leaf; unfold FloatKernel.ksignbit; model_side.
Qed.
#[export] Hint Resolve ksignbit_spec : kernel_specs.

(* ktrunc_wrap: the truncated value wrapped into a machine integer type. *)
Lemma wrapped_multiple : forall w s a, machine w s = true -> (a mod 2 ^ Z.of_nat w = 0)%Z ->
  wrapped w s a = 0%Z /\ wrapped w s (- a) = 0%Z.
Proof.
  intros w s a Hm H. pose proof (machine_facts w s Hm) as (W1 & W2 & P1 & P2).
  assert (H' : ((- a) mod 2 ^ Z.of_nat w = 0)%Z) by (apply Z.mod_opp_l_z; lia).
  unfold wrapped, unbounded. replace (Nat.eqb w 0) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [andb].
  rewrite Hm, H, H'.
  destruct (Nat.eqb s 0); cbn [andb]; replace (2 ^ (Z.of_nat w - 1) <=? 0)%Z with false by (symmetry; apply Z.leb_gt; lia);
    split; reflexivity.
Qed.

Lemma wrapped_bounds : forall w s z, machine w s = true -> (- 2 ^ 63 <= wrapped w s z < 2 ^ 64)%Z.
Proof.
  intros w s z Hm. pose proof (machine_facts w s Hm) as (W1 & W2 & P1 & P2).
  pose proof (Z.mod_pos_bound z (2 ^ Z.of_nat w) ltac:(lia)).
  unfold wrapped, unbounded. replace (Nat.eqb w 0) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [andb].
  rewrite Hm. cbv zeta. destruct (Nat.eqb s 0); cbn [andb];
    [destruct (Z.leb_spec (2 ^ (Z.of_nat w - 1)) (z mod 2 ^ Z.of_nat w))|]; lia.
Qed.
(* A wrapped value read back as a Wide. *)
Ltac wrapped_mods :=
  repeat match goal with
  | |- context [((wrapped ?w ?s ?z + ?h) mod ?m - ?h)%Z] =>
      let H := fresh in pose proof (wrapped_bounds w s z ltac:(assumption)) as H;
      rewrite (Z.mod_small (wrapped w s z + h) m) by (numbers; lia); clear H; rewrite Z.add_simpl_r
  end.

Lemma ktrunc_wrap_spec : forall refuse a b c F x w s M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (enc_int w s) -> fits_width w ->
  (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::ktrunc_wrap") [a; b; c]) M k
    (yields (VOpt (RInt (KI 128))
       (if machine w s then Some (V_wide (wrapped w s (FloatKernel.ktrunc (model F) x))) else None))) only_allocation.
Proof.
  intros refuse a b c F x w s M k B A1 A2 A3 W X. pose proof (FloatKernel.operand_view (model F) x) as Ox.
  destruct (machine w s) eqn:Hm.
  2: destruct F; enter; repeat bind; drive; leaf; reflexivity.
  pose proof (machine_facts w s Hm) as (W1 & W2 & P1 & P2).
  pose proof (wrapped_multiple w s 0 Hm (Z.mod_0_l (2 ^ Z.of_nat w) ltac:(lia))) as [Wz _].
  destruct (FloatKernel.classify (model F) x) eqn:Cx; try specialize (Ox eq_refl).
  1-3: destruct F; numerals; enter; repeat bind; drive; leaf; unfold FloatKernel.ktrunc; rewrite Cx; symmetry; exact Wz.
  destruct Ox as (Hm' & Hq & _). pose proof (format_facts F) as (Fp & Fe & _).
  pose proof (pow2_le (prec (model F)) 53 ltac:(lia)) as Pp.
  destruct (Z.ltb_spec (FloatKernel.kfin_q (model F) x + emin (model F)) 0) as [Neg|Pos].
  - assert (Dm : (0 <= FloatKernel.kfin_m (model F) x / 2 ^ (- emin (model F) - FloatKernel.kfin_q (model F) x)
                  <= FloatKernel.kfin_m (model F) x)%Z).
    { pose proof (pow2_pos (- emin (model F) - FloatKernel.kfin_q (model F) x) ltac:(lia)).
      split; [apply Z.div_pos | apply Z.div_le_upper_bound]; nia. }
    destruct F; numbers; numerals; enter; repeat bind; drive.
    all: leaf; unfold FloatKernel.ktrunc; rewrite Cx; model_side; wrapped_mods; cbn [FloatKernel.signed]; reflexivity.
  - destruct (Z.leb_spec (Z.of_nat w) (FloatKernel.kfin_q (model F) x + emin (model F))) as [Big|Small].
    + pose proof (FloatKernel.shift_wrap (FloatKernel.kfin_m (model F) x) (FloatKernel.kfin_q (model F) x + emin (model F))
        (Z.of_nat w) ltac:(lia)) as SW.
      pose proof (wrapped_multiple w s _ Hm SW) as [Z1 Z2].
      destruct F; numbers; numerals; enter; repeat bind; drive.
      all: leaf; unfold FloatKernel.ktrunc; rewrite Cx; model_side;
        destruct (FloatKernel.fsign _ x); cbn [FloatKernel.signed]; symmetry; assumption.
    + pose proof (pow2_le (FloatKernel.kfin_q (model F) x + emin (model F)) 63 ltac:(lia)) as P3.
      assert (Bm : (0 <= FloatKernel.kfin_m (model F) x * 2 ^ (FloatKernel.kfin_q (model F) x + emin (model F)) < 2 ^ 116)%Z).
      { pose proof (pow2_pos (FloatKernel.kfin_q (model F) x + emin (model F)) ltac:(lia)).
        assert (E : (2 ^ 116 = 2 ^ 53 * 2 ^ 63)%Z) by reflexivity. nia. }
      destruct F; numbers; numerals; enter; repeat bind; drive.
      all: leaf; unfold FloatKernel.ktrunc; rewrite Cx; model_side; wrapped_mods; cbn [FloatKernel.signed]; reflexivity.
Qed.
#[export] Hint Resolve ktrunc_wrap_spec : kernel_specs.
