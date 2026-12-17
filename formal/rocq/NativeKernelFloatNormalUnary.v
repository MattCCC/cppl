(* kernel/src/float_terms.cpp: normalize_float_primitive on the negation and the classification of one operand. *)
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

Lemma normalize_neg : forall T t0, normalizes FNeg T [t0].
Proof. intros T t0. normalize_each T. Qed.
Lemma normalize_is_nan : forall T t0, normalizes IsNan T [t0].
Proof. intros T t0. normalize_each T. Qed.
Lemma normalize_is_inf : forall T t0, normalizes IsInf T [t0].
Proof. intros T t0. normalize_each T. Qed.
Lemma normalize_is_finite : forall T t0, normalizes IsFinite T [t0].
Proof. intros T t0. normalize_each T. Qed.
Lemma normalize_signbit : forall T t0, normalizes Signbit T [t0].
Proof. intros T t0. normalize_each T. Qed.
