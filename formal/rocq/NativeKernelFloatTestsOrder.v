From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Definition float_is1_body : helper (floats "is1" 0) 1 := ltac:(capture_helper).
Definition float_is0_body : helper (floats "is0" 0) 1 := ltac:(capture_helper).

Lemma selected_float_is1 : forall pick refuse a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (helper_call float_is1_body pick refuse [a]) M n (yields (enc_of_prop (FloatFacts.is1 t))) only_allocation.
Proof. intros pick refuse a t M n B A T. enter_helper. inline_terms. inline_props. unfold pure. run_helpers. all: close. Qed.

Lemma selected_float_is0 : forall pick refuse a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (helper_call float_is0_body pick refuse [a]) M n (yields (enc_of_prop (FloatFacts.is0 t))) only_allocation.
Proof. intros pick refuse a t M n B A T. enter_helper. inline_terms. inline_props. unfold pure. run_helpers. all: close. Qed.
