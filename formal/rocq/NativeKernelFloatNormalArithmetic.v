(* kernel/src/float_terms.cpp: normalize_float_primitive on subtraction and division. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps NativeKernelFloatFold NativeKernelFloatNormal.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/float_terms.cpp" name nth) (only parsing).
Lemma normalize_sub : forall T t0 t1, normalizes FSub T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
Lemma normalize_div : forall T t0 t1, normalizes FDiv T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
