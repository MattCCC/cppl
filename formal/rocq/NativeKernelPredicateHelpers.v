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

Definition negation_keeps_body : helper (floats "negation_keeps" 0) 2 := ltac:(capture_helper).
Definition nan_operand_body : helper (floats "nan_operand" 0) 3 := ltac:(capture_helper).
Definition finite_not_nan_body : helper (floats "finite_not_nan" 0) 2 := ltac:(capture_helper).

Lemma selected_negation_keeps : forall pick refuse a b o F M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  pure (helper_call negation_keeps_body pick refuse [a; b]) M n
    (yields (enc_of_prop (FloatFacts.all1 F (PEq u1 (FloatFacts.f1 o F (FloatFacts.f1 FNeg F (Var 0))) (FloatFacts.f1 o F (Var 0))))))
    only_allocation.
Proof.
  intros pick refuse a b o F M n B A1 A2. enter_helper. inline_terms. inline_props. inline (floats "all1" 0).
  named_consts. unfold pure. run_helpers. all: close.
Qed.

Lemma selected_nan_operand : forall pick refuse a b c o F k i M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) -> gives M c (VInt k (Z.of_nat i)) ->
  fits_index i ->
  pure (helper_call nan_operand_body pick refuse [a; b; c]) M n
    (yields (enc_of_prop (FloatFacts.all2 F (PImp (FloatFacts.is1 (FloatFacts.f1 IsNan F (Var i)))
       (FloatFacts.is1 (FloatFacts.f1 IsNan F (FloatFacts.f2 o F (Var 1) (Var 0)))))))) only_allocation.
Proof. intros pick refuse a b c o F k i M n B A1 A2 A3 I. numerals. enter_helper. named_consts. unfold pure. run_helpers. all: close. Qed.

Lemma selected_finite_not_nan : forall pick refuse a b o F M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  pure (helper_call finite_not_nan_body pick refuse [a; b]) M n
    (yields (enc_of_prop (FloatFacts.all2 F (PImp (FloatFacts.is1 (FloatFacts.f1 IsFinite F (Var 1)))
       (PImp (FloatFacts.is1 (FloatFacts.f1 IsFinite F (Var 0)))
          (FloatFacts.is0 (FloatFacts.f1 IsNan F (FloatFacts.f2 o F (Var 1) (Var 0))))))))) only_allocation.
Proof. intros pick refuse a b o F M n B A1 A2. enter_helper. named_consts. unfold pure. run_helpers. all: close. Qed.
