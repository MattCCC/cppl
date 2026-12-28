From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactTerms NativeKernelIntFactTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.


Abbreviation primitive_factory name := ltac:(function_number "kernel/include/cppl/kernel/term.hpp" name 0) (only parsing).

Theorem less_parameter : forall (from_list : bool) E a b w s M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat (op_number OLe))) ->
  gives M b (enc_int w (sign_number s)) -> fits_width w ->
  pure (kernel E (primitive_factory "Term::primitive")
    [a;b;RVal ((if from_list then VInit else VVec (RClass C_Term)) [enc_of_term (Var 1);enc_of_term (Var 0)])]) M n
    (yields (enc_of_term (Prim OLe w s [Var 1;Var 0]))) only_allocation.
Proof.
  intros * B A1 A2 W. destruct from_list; enter; unfold pure; fact_run.
  all: try close. all: leave; unfold yields; rewrite enc_term_prim; reflexivity.
Qed.

Theorem less_list_spec : forall E a b w s M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat (op_number OLe))) ->
  gives M b (enc_int w (sign_number s)) -> fits_width w ->
  pure (kernel E (primitive_factory "Term::primitive")
    [a;b;RVal (VInit [enc_of_term (Var 1);enc_of_term (Var 0)])]) M n
    (yields (enc_of_term (Prim OLe w s [Var 1;Var 0]))) only_allocation.
Proof. exact (less_parameter true). Qed.

Theorem trunc_parameter : forall (from_list : bool) E a b T x M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number FTrunc))) ->
  gives M b (enc_ty T) -> ty_fits T -> term_fits x ->
  pure (kernel E (primitive_factory "Term::float_primitive")
    [a;b;RVal ((if from_list then VInit else VVec (RClass C_Term)) [enc_of_term x])]) M n
    (yields (enc_of_term (FPrim FTrunc T [x]))) only_allocation.
Proof.
  intros * B A1 A2 Ty X. destruct from_list; enter; unfold pure; fact_run.
  all: try close. all: leave; unfold yields; rewrite enc_term_fprim; reflexivity.
Qed.

Theorem trunc_list_spec : forall E a b T x M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number FTrunc))) ->
  gives M b (enc_ty T) -> ty_fits T -> term_fits x ->
  pure (kernel E (primitive_factory "Term::float_primitive")
    [a;b;RVal (VInit [enc_of_term x])]) M n
    (yields (enc_of_term (FPrim FTrunc T [x]))) only_allocation.
Proof. exact (trunc_parameter true). Qed.
