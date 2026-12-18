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
  NativeKernelMonotoneHelpers NativeKernelHelperCoverage NativeKernelHelperLinks NativeKernelNestedQuantifiers
  NativeKernelNestedRelations NativeKernelNestedMoves NativeKernelNestedMono0.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Lemma nested_mono2 : forall pick refuse a c d F P Q x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> prop_fits P -> prop_fits Q -> term_fits x -> term_fits y ->
  pure (assembled link_mono pick refuse [a; RVal (VInit [enc_of_prop P; enc_of_prop Q]); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [P; Q] x y))) only_allocation.
Proof. intros pick refuse a c d F P Q x y M n B A1 A3 A4 H1 H2 X Y.
  run_nested_mono. all: close. Optimize Proof. Qed.

#[export] Hint Resolve nested_mono2 : kernel_specs.
