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

Definition float_implies_body : helper (floats "implies" 0) 2 := ltac:(capture_helper).
Definition float_all1_body : helper (floats "all1" 0) 2 := ltac:(capture_helper).
Definition float_fle_body : helper (floats "fle" 0) 3 := ltac:(capture_helper).
Definition float_flt_body : helper (floats "flt" 0) 3 := ltac:(capture_helper).

Lemma selected_float_implies : forall pick refuse a b P Q M n,
  below n M -> gives M a (enc_of_prop P) -> gives M b (enc_of_prop Q) -> prop_fits P -> prop_fits Q ->
  pure (helper_call float_implies_body pick refuse [a; b]) M n (yields (enc_of_prop (PImp P Q))) only_allocation.
Proof. intros pick refuse a b P Q M n B A1 A2 H1 H2. enter_helper. inline_props. unfold pure. run_helpers. all: close. Qed.

Lemma selected_float_all1 : forall pick refuse a b F P M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_prop P) -> prop_fits P ->
  pure (helper_call float_all1_body pick refuse [a; b]) M n (yields (enc_of_prop (FloatFacts.all1 F P))) only_allocation.
Proof. intros pick refuse a b F P M n B A1 A2 H. enter_helper. inline_terms. inline_props. unfold pure. run_helpers. all: close. Qed.

Lemma selected_float_fle : forall pick refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_term x) -> gives M c (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (helper_call float_fle_body pick refuse [a; b; c]) M n (yields (enc_of_prop (FloatFacts.fle F x y))) only_allocation.
Proof.
  intros pick refuse a b c F x y M n B A1 A2 A3 X Y. enter_helper. inline_terms. inline_props. inline (floats "f2" 0). inline (floats "is1" 0).
  named_consts. unfold pure. run_helpers. all: close.
Qed.

Lemma selected_float_flt : forall pick refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_term x) -> gives M c (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (helper_call float_flt_body pick refuse [a; b; c]) M n (yields (enc_of_prop (FloatFacts.flt F x y))) only_allocation.
Proof.
  intros pick refuse a b c F x y M n B A1 A2 A3 X Y. enter_helper. inline_terms. inline_props. inline (floats "f2" 0). inline (floats "is1" 0).
  named_consts. unfold pure. run_helpers. all: close.
Qed.
