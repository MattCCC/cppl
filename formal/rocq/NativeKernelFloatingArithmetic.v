(* Arithmetic on the floating encodings in kernel/src/floating.cpp. *)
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

(* A finite operand already fits the significand and exponent parameter
   types. Discharge their integer conversions before the member call. *)
Ltac finite_units :=
  repeat match goal with
  | H : FloatKernel.operand _ ?m ?q |- context [(?m mod ?b)%Z] =>
      let M := fresh "M" in let Q := fresh "Q" in
      pose proof H as (M & Q & _); numbers; powers;
      rewrite (Z.mod_small m b) by lia
  end; small_mods; rewrite ?Z.add_simpl_r.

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
  all: try (progress finite_units; drive).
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
  all: try (progress finite_units; drive).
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
  all: try (progress finite_units; drive).
  all: leaf; unfold FloatKernel.kdiv; finish_mods; model_side.
Qed.
#[export] Hint Resolve kdiv_spec : kernel_specs.
