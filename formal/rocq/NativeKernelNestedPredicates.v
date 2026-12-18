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
  NativeKernelMonotoneHelpers NativeKernelHelperCoverage NativeKernelHelperLinks NativeKernelNestedQuantifiers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Definition link_negation_keeps : linked negation_keeps_body :=
  ltac:(link_to [leaf float_all1_body; leaf float_f1_body]).

Lemma nested_negation_keeps : forall pick refuse a b o F M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  pure (assembled link_negation_keeps pick refuse [a; b]) M n
    (yields (enc_of_prop (FloatFacts.all1 F (PEq u1 (FloatFacts.f1 o F (FloatFacts.f1 FNeg F (Var 0))) (FloatFacts.f1 o F (Var 0))))))
    only_allocation.
Proof.
  intros pick refuse a b o F M n B A1 A2. inline_terms. inline_props.
  unfold pure. enter_nested. named_consts. run_nested. all: close.
Qed.

#[export] Hint Resolve nested_negation_keeps : kernel_specs.

Definition link_nan_operand : linked nan_operand_body :=
  ltac:(link_to [leaf float_implies_body; leaf float_is1_body; leaf float_f1_body; leaf float_f2_body; branch link_all2]).

Lemma nested_nan_operand : forall pick refuse a b c o F k i M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) -> gives M c (VInt k (Z.of_nat i)) ->
  fits_index i ->
  pure (assembled link_nan_operand pick refuse [a; b; c]) M n
    (yields (enc_of_prop (FloatFacts.all2 F (PImp (FloatFacts.is1 (FloatFacts.f1 IsNan F (Var i)))
       (FloatFacts.is1 (FloatFacts.f1 IsNan F (FloatFacts.f2 o F (Var 1) (Var 0)))))))) only_allocation.
Proof. intros pick refuse a b c o F k i M n B A1 A2 A3 I. numerals. unfold pure. enter_nested. named_consts. run_nested. all: close. Qed.

#[export] Hint Resolve nested_nan_operand : kernel_specs.

Definition link_finite_not_nan : linked finite_not_nan_body :=
  ltac:(link_to [leaf float_implies_body; leaf float_is1_body; leaf float_is0_body; leaf float_f1_body; leaf float_f2_body; branch link_all2]).

Lemma nested_finite_not_nan : forall pick refuse a b o F M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  pure (assembled link_finite_not_nan pick refuse [a; b]) M n
    (yields (enc_of_prop (FloatFacts.all2 F (PImp (FloatFacts.is1 (FloatFacts.f1 IsFinite F (Var 1)))
       (PImp (FloatFacts.is1 (FloatFacts.f1 IsFinite F (Var 0)))
          (FloatFacts.is0 (FloatFacts.f1 IsNan F (FloatFacts.f2 o F (Var 1) (Var 0))))))))) only_allocation.
Proof. intros pick refuse a b o F M n B A1 A2. unfold pure. enter_nested. named_consts. run_nested. all: close. Qed.

#[export] Hint Resolve nested_finite_not_nan : kernel_specs.
