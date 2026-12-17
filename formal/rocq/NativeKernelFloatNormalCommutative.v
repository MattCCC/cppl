(* Normalization of the two operations that exchange operands. *)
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
Ltac normalize_exchange T := normalize_start;
  destruct (admit_native_type (encode_native_type T)) as [T'|] eqn:Ad; destruct T as [w s|i us|U k|G];
  abstract (start_parameters; inline_terms; term_run;
  try solve [normalized_error | normalized_raised];
  repeat (unstick; term_run; try solve [normalized_error | normalized_raised]);
  normalized_good).
Lemma normalize_add : forall T t0 t1, normalizes FAdd T [t0; t1].
Proof. intros T t0 t1. normalize_exchange T. Qed.
Lemma normalize_mul : forall T t0 t1, normalizes FMul T [t0; t1].
Proof. intros T t0 t1. normalize_exchange T. Qed.
