From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair
  NativeKernelFloatBindings NativeKernelFloatTermsOrder NativeKernelFloatTestsOrder
  NativeKernelIntegerBindings NativeKernelQuotientOrder NativeKernelPredicateHelpers
  NativeKernelMonotoneHelpers NativeKernelHelperCoverage NativeKernelHelperLinks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Lemma nested_fin : forall pick refuse a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_term x) -> term_fits x ->
  pure (assembled link_fin pick refuse [a; b]) M n (yields (enc_of_prop (FloatFacts.fin F x))) only_allocation.
Proof.
  intros pick refuse a b F x M n B A1 A2 X. inline_terms. inline_props.
  named_consts. unfold pure. run_nested. all: close.
Qed.

Lemma nested_fle : forall pick refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_term x) -> gives M c (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (assembled link_fle pick refuse [a; b; c]) M n (yields (enc_of_prop (FloatFacts.fle F x y))) only_allocation.
Proof.
  intros pick refuse a b c F x y M n B A1 A2 A3 X Y. inline_terms. inline_props.
  named_consts. unfold pure. run_nested. all: close.
Qed.

Lemma nested_flt : forall pick refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_term x) -> gives M c (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (assembled link_flt pick refuse [a; b; c]) M n (yields (enc_of_prop (FloatFacts.flt F x y))) only_allocation.
Proof.
  intros pick refuse a b c F x y M n B A1 A2 A3 X Y. inline_terms. inline_props.
  named_consts. unfold pure. run_nested. all: close.
Qed.

#[export] Hint Resolve nested_fin nested_fle nested_flt : kernel_specs.
