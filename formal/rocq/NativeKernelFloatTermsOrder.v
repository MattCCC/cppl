From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Definition float_f1_body : helper (floats "f1" 0) 3 := ltac:(capture_helper).
Definition float_f2_body : helper (floats "f2" 0) 4 := ltac:(capture_helper).

Lemma selected_float_f1 : forall pick refuse a b c o F x M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  gives M c (enc_of_term x) -> term_fits x ->
  pure (helper_call float_f1_body pick refuse [a; b; c]) M n (yields (enc_of_term (FloatFacts.f1 o F x))) only_allocation.
Proof. intros pick refuse a b c o F x M n B A1 A2 A3 X. enter_helper. inline_terms. unfold pure. run_pairs. all: close. Qed.

Lemma selected_float_f2 : forall pick refuse a b c d o F x y M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  gives M c (enc_of_term x) -> gives M d (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (helper_call float_f2_body pick refuse [a; b; c; d]) M n (yields (enc_of_term (FloatFacts.f2 o F x y))) only_allocation.
Proof. intros pick refuse a b c d o F x y M n B A1 A2 A3 A4 X Y. enter_helper. inline_terms. unfold pure. run_pairs. all: close. Qed.
