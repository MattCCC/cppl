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

Lemma nested_all2 : forall pick refuse a b F P M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_prop P) -> prop_fits P ->
  pure (assembled link_all2 pick refuse [a; b]) M n (yields (enc_of_prop (FloatFacts.all2 F P))) only_allocation.
Proof.
  intros pick refuse a b F P M n B A1 A2 H. inline_terms. inline_props.
  unfold pure. run_nested. all: close.
Qed.

Lemma nested_all3 : forall pick refuse a b F P M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_prop P) -> prop_fits P ->
  pure (assembled link_all3 pick refuse [a; b]) M n (yields (enc_of_prop (FloatFacts.all3 F P))) only_allocation.
Proof.
  intros pick refuse a b F P M n B A1 A2 H. inline_terms. inline_props.
  unfold pure. run_nested. all: close.
Qed.

Lemma nested_int_all3 : forall pick refuse a b w s P M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop P) -> fits_width w -> prop_fits P ->
  pure (assembled link_int_all3 pick refuse [RLoc a; b]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) (PAll (TInt w s) P))))) only_allocation.
Proof.
  intros pick refuse a b w s P M n B A1 A2 W H. references. numerals. inline_props.
  unfold pure. run_nested. all: close.
Qed.

#[export] Hint Resolve nested_all2 nested_all3 nested_int_all3 : kernel_specs.
