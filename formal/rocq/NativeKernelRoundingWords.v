From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps.
From CppL Require Import NativeKernelFloatFold.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair
  NativeKernelFloatingSupport NativeKernelLiteralOrder NativeKernelRoundingPrimitives NativeKernelRoundingAdd NativeKernelRoundingSubtract
  NativeKernelRoundingMultiply NativeKernelRoundingDivide NativeKernelRoundingCast NativeKernelRoundingFromInt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Unset Lia Cache.

(* Carry the word bound and the equation with the specified result through
   the interpreter without evaluating the symbolic floating expression. *)
Lemma rounded_kadd_word : forall pick refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  canonical F x -> canonical F y ->
  pure (add_with_rounding pick refuse [a; b; c]) M n (word_result (FloatKernel.kadd (fformat F) x y)) nothing.
Proof. named_word add_with_rounding_spec kadd_word. Qed.

Lemma rounded_ksub_word : forall pick refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  canonical F x -> canonical F y ->
  pure (sub_with_rounding pick refuse [a; b; c]) M n (word_result (FloatKernel.ksub (fformat F) x y)) nothing.
Proof. named_word sub_with_rounding_spec ksub_word. Qed.

Lemma rounded_kmul_word : forall pick refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  canonical F x -> canonical F y ->
  pure (mul_with_rounding pick refuse [a; b; c]) M n (word_result (FloatKernel.kmul (fformat F) x y)) nothing.
Proof. named_word mul_with_rounding_spec kmul_word. Qed.

Lemma rounded_kdiv_word : forall pick refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  canonical F x -> canonical F y ->
  pure (div_with_rounding pick refuse [a; b; c]) M n (word_result (FloatKernel.kdiv (fformat F) x y)) only_allocation.
Proof. named_word div_with_rounding_spec kdiv_word. Qed.

Lemma rounded_kof_int_word : forall pick refuse a b F z M n,
  below n M -> gives M a (V_fmt F) -> gives M b (V_wide z) -> fits_wide z ->
  pure (int_with_rounding pick refuse [a; b]) M n (word_result (FloatKernel.kof_int (fformat F) z)) nothing.
Proof.
  intros. eapply pure_weaken; [eapply int_with_rounding_spec; eassumption | | auto].
  intros r Y; unfold yields in Y; subst r; eexists; split; [reflexivity | split; [apply kof_int_word | reflexivity]].
Qed.

Lemma rounded_kconvert_word : forall pick refuse a b c G F x M n,
  below n M -> gives M a (V_fmt G) -> gives M b (V_fmt F) -> gives M c (VInt (KU 64) x) -> canonical G x ->
  pure (cast_with_rounding pick refuse [a; b; c]) M n
    (word_result (FloatKernel.kconvert (fformat G) (fformat F) x)) nothing.
Proof. named_word cast_with_rounding_spec kconvert_word. Qed.
