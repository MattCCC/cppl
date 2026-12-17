(* The fields and classification of a native floating value. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import FloatRound.
From CppL Require FloatOps FloatEncode FloatCell FloatKernel Semantics.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelLogic NativeKernelTypes.
From CppL Require Export NativeKernelFloatingSupport.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
Unset Lia Cache.

(* The helpers of the unnamed namespace. *)
Lemma log2_spec : forall refuse a ka z M k,
  below k M -> gives M a (VInt ka z) -> (0 <= z < 2 ^ 128)%Z ->
  pure (kernel refuse (here "floating::log2") [a]) M k (yields (VInt (KI 64) (Z.log2 z))) nothing.
Proof.
  intros refuse a ka z M k B A R. pose proof (Z.log2_nonneg z) as L0.
  assert (L1 : (Z.log2 z < 128)%Z) by (destruct (Z.eq_dec z 0) as [->|]; [cbn; lia | apply Z.log2_lt_pow2; lia]).
  pose proof (Z.log2_nonneg (z / 2 ^ 64)) as L2.
  assert (L3 : (Z.log2 (z / 2 ^ 64) < 64)%Z).
  { destruct (Z.eq_dec (z / 2 ^ 64) 0) as [->|]; [cbn; lia|].
    apply Z.log2_lt_pow2; [|apply Z.div_lt_upper_bound]; try lia.
    assert (0 <= z / 2 ^ 64)%Z by (apply Z.div_pos; lia). lia. }
  numerals. enter. repeat bind. drive.
  all: try lia.
  all: leaf; small_mods.
  all: try (subst; reflexivity).
  all: try lia.
  all: pose proof (log2_high z) as LH; numerals; specialize (LH ltac:(Z.div_mod_to_equations; lia)); lia.
Qed.
#[export] Hint Resolve log2_spec : kernel_specs.

Lemma pow2_spec : forall refuse a ka z M k,
  below k M -> gives M a (VInt ka z) -> (0 <= z < 128)%Z ->
  pure (kernel refuse (here "floating::pow2") [a]) M k (yields (VInt (KU 128) (2 ^ z))) nothing.
Proof.
  intros refuse a ka z M k B A R. pose proof (pow2_pos z ltac:(lia)).
  assert (2 ^ z < 2 ^ 128)%Z by (apply Z.pow_lt_mono_r; lia).
  numerals. enter. repeat bind. drive. all: try lia. all: leaf; small_mods; lia.
Qed.
#[export] Hint Resolve pow2_spec : kernel_specs.

Lemma shifted_down_spec : forall refuse a b ka kb n z M k,
  below k M -> gives M a (VInt ka n) -> gives M b (VInt kb z) -> (0 <= n < 2 ^ 128)%Z -> (0 <= z < 2 ^ 63)%Z ->
  pure (kernel refuse (here "floating::shifted_down") [a; b]) M k (yields (VInt (KU 128) (n / 2 ^ z))) nothing.
Proof.
  intros refuse a b ka kb n z M k B A1 A2 N R.
  assert (S : (128 <= z)%Z -> (n / 2 ^ z = 0)%Z).
  { intros H. apply Z.div_small. split; [lia|]. apply Z.lt_le_trans with (2 ^ 128)%Z; [lia | apply Z.pow_le_mono_r; lia]. }
  pose proof (quotient_bounds n (2 ^ z) ltac:(lia) ltac:(apply Z.pow_pos_nonneg; lia)) as Q.
  numerals. enter. repeat bind. drive. all: try lia.
  all: leaf; small_mods; first [symmetry; apply S; lia | reflexivity | lia].
Qed.
#[export] Hint Resolve shifted_down_spec : kernel_specs.

Lemma low_bits_spec : forall refuse a b ka kb n z M k,
  below k M -> gives M a (VInt ka n) -> gives M b (VInt kb z) -> (0 <= n < 2 ^ 128)%Z -> (0 <= z < 2 ^ 63)%Z ->
  pure (kernel refuse (here "floating::low_bits") [a; b]) M k (yields (VInt (KU 128) (n mod 2 ^ z))) nothing.
Proof.
  intros refuse a b ka kb n z M k B A1 A2 N R.
  assert (S : (128 <= z)%Z -> (n mod 2 ^ z = n)%Z).
  { intros H. apply Z.mod_small. split; [lia|]. apply Z.lt_le_trans with (2 ^ 128)%Z; [lia | apply Z.pow_le_mono_r; lia]. }
  assert (P : (z < 128)%Z -> (0 < 2 ^ z < 2 ^ 128)%Z) by
    (intros H; split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_lt_mono_r; lia]).
  pose proof (Z.mod_pos_bound n (2 ^ z) ltac:(apply Z.pow_pos_nonneg; lia)).
  numerals. enter. repeat bind. drive. all: try (specialize (P ltac:(lia))). all: try lia.
  all: leaf; small_mods; first [symmetry; apply S; lia | rewrite low_mask by lia; reflexivity | lia].
Qed.
#[export] Hint Resolve low_bits_spec : kernel_specs.

(* The format and the fields of an encoding. *)
Lemma format_of_spec : forall refuse a F M k,
  below k M -> gives M a (V_fmt F) ->
  pure (kernel refuse (here "floating::format_of") [a]) M k (yields (V_format F)) nothing.
Proof. intros refuse a F M k B A. destruct F; enter; repeat bind; drive; leaf; reflexivity. Qed.
#[export] Hint Resolve format_of_spec : kernel_specs.

Lemma hp_spec : forall refuse a F M k,
  below k M -> gives M a (V_fmt F) ->
  pure (kernel refuse (here "floating::hp") [a]) M k (yields (VInt (KU 64) (FloatEncode.hp (model F)))) nothing.
Proof. intros refuse a F M k B A. destruct F; enter; repeat bind; drive; leaf; numbers; reflexivity. Qed.
#[export] Hint Resolve hp_spec : kernel_specs.

Lemma top_spec : forall refuse a F M k,
  below k M -> gives M a (V_fmt F) ->
  pure (kernel refuse (here "floating::top") [a]) M k (yields (VInt (KU 64) (FloatEncode.top (model F)))) nothing.
Proof. intros refuse a F M k B A. destruct F; enter; repeat bind; drive; leaf; numbers; reflexivity. Qed.
#[export] Hint Resolve top_spec : kernel_specs.

Lemma span_spec : forall refuse a F M k,
  below k M -> gives M a (V_fmt F) ->
  pure (kernel refuse (here "floating::span") [a]) M k (yields (VInt (KU 64) (FloatEncode.span (model F)))) nothing.
Proof. intros refuse a F M k B A. destruct F; enter; repeat bind; drive; leaf; numbers; reflexivity. Qed.
#[export] Hint Resolve span_spec : kernel_specs.

Lemma sbit_spec : forall refuse a b F s M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VBool s) ->
  pure (kernel refuse (here "floating::sbit") [a; b]) M k (yields (VInt (KU 64) (FloatEncode.sbit (model F) s))) nothing.
Proof.
  intros refuse a b F s M k B A1 A2. destruct F, s; enter; repeat bind; drive; leaf; numbers; reflexivity.
Qed.
#[export] Hint Resolve sbit_spec : kernel_specs.

Lemma fsign_spec : forall refuse a b F x M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::fsign") [a; b]) M k (yields (VBool (FloatKernel.fsign (model F) x))) nothing.
Proof.
  intros refuse a b F x M k B A1 A2 X.
  destruct F; numerals; enter; repeat bind; drive; leaf; unfold FloatKernel.fsign; numbers; reflexivity.
Qed.
#[export] Hint Resolve fsign_spec : kernel_specs.

Lemma fexp_spec : forall refuse a b F x M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::fexp") [a; b]) M k (yields (VInt (KU 64) (FloatKernel.fexp (model F) x))) nothing.
Proof.
  intros refuse a b F x M k B A1 A2 X.
  destruct F; numerals; enter; repeat bind; drive; leaf; unfold FloatKernel.fexp; numbers; reflexivity.
Qed.
#[export] Hint Resolve fexp_spec : kernel_specs.

Lemma ffrac_spec : forall refuse a b F x M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::ffrac") [a; b]) M k (yields (VInt (KU 64) (FloatKernel.ffrac (model F) x))) nothing.
Proof.
  intros refuse a b F x M k B A1 A2 X.
  destruct F; numerals; enter; repeat bind; drive; leaf; unfold FloatKernel.ffrac; numbers; reflexivity.
Qed.
#[export] Hint Resolve ffrac_spec : kernel_specs.

Lemma kfin_m_spec : forall refuse a b F x M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::kfin_m") [a; b]) M k (yields (VInt (KU 64) (FloatKernel.kfin_m (model F) x))) nothing.
Proof.
  intros refuse a b F x M k B A1 A2 X. pose proof (FloatKernel.fields_range (model F) x) as (E & T & _).
  destruct F; numbers; numerals; enter; repeat bind; drive.
  all: leaf; unfold FloatKernel.kfin_m; model_side.
Qed.
#[export] Hint Resolve kfin_m_spec : kernel_specs.

Lemma kfin_q_spec : forall refuse a b F x M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::kfin_q") [a; b]) M k (yields (VInt (KI 64) (FloatKernel.kfin_q (model F) x))) nothing.
Proof.
  intros refuse a b F x M k B A1 A2 X. pose proof (FloatKernel.fields_range (model F) x) as (E & T & _).
  destruct F; numbers; numerals; enter; repeat bind; drive.
  all: leaf; unfold FloatKernel.kfin_q; model_side.
Qed.
#[export] Hint Resolve kfin_q_spec : kernel_specs.

Lemma classify_spec : forall refuse a b F x M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::classify") [a; b]) M k
    (yields (VEnum E_KClass (class_number (FloatKernel.classify (model F) x)))) nothing.
Proof.
  intros refuse a b F x M k B A1 A2 X. pose proof (FloatKernel.fields_range (model F) x) as (E & T & _).
  destruct F; numbers; numerals; enter; repeat bind; drive.
  all: leaf; unfold FloatKernel.classify; model_side.
Qed.
#[export] Hint Resolve classify_spec : kernel_specs.

Lemma knan_spec : forall refuse a F M k,
  below k M -> gives M a (V_fmt F) ->
  pure (kernel refuse (here "floating::knan") [a]) M k (yields (VInt (KU 64) (FloatKernel.knan (model F)))) nothing.
Proof. intros refuse a F M k B A. destruct F; enter; repeat bind; drive; leaf; reflexivity. Qed.
#[export] Hint Resolve knan_spec : kernel_specs.

Lemma kinf_spec : forall refuse a b F s M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VBool s) ->
  pure (kernel refuse (here "floating::kinf") [a; b]) M k (yields (VInt (KU 64) (FloatKernel.kinf (model F) s))) nothing.
Proof. intros refuse a b F s M k B A1 A2. destruct F, s; enter; repeat bind; drive; leaf; reflexivity. Qed.
#[export] Hint Resolve kinf_spec : kernel_specs.

Lemma canonicalb_spec : forall refuse a b F x M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (here "floating::canonicalb") [a; b]) M k
    (yields (VBool (FloatEncode.canonicalb (model F) x))) nothing.
Proof.
  intros refuse a b F x M k B A1 A2 X. pose proof (FloatKernel.fields_range (model F) x) as (E & T & _).
  destruct F; numbers; numerals; enter; repeat bind; drive.
  all: leaf; unfold FloatEncode.canonicalb; fold_fields; numbers; truth.
Qed.
#[export] Hint Resolve canonicalb_spec : kernel_specs.
