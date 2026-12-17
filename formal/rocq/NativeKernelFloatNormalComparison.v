(* kernel/src/float_terms.cpp: normalize_float_primitive on the comparisons. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps NativeKernelFloatFold NativeKernelFloatNormal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Lemma normalize_eq : forall T t0 t1, normalizes FEq T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
Lemma normalize_lt : forall T t0 t1, normalizes FLt T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
Lemma normalize_le : forall T t0 t1, normalizes FLe T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
Lemma normalize_unord : forall T t0 t1, normalizes FUnord T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
