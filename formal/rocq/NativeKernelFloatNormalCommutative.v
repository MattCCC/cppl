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
(* fadd and fmul exchange two operands in place: each is an object with its own
   storage, so places into the vector end there. *)
Lemma enc_term_compound : forall t, is_scalar (enc_of_term t) = false.
Proof. intros []; reflexivity. Qed.
Ltac exchanged :=
  lazymatch goal with |- wp (store (negb (is_scalar (enc_of_term ?t))) _ _) _ _ _ => rewrite (enc_term_compound t); cbn [negb] end.
Ltac normalize_exchange T := normalize_start;
  destruct (admit_native_type (encode_native_type T)) as [T'|] eqn:Ad; destruct T as [w s|i us|U k|G];
  abstract (start_parameters; inline_terms; term_run;
  try solve [normalized_error | normalized_raised];
  repeat (first [exchanged | unstick]; term_run; try solve [normalized_error | normalized_raised]);
  normalized_good).
Lemma normalize_add : forall T t0 t1, normalizes FAdd T [t0; t1].
Proof. intros T t0 t1. normalize_exchange T. Qed.
Lemma normalize_mul : forall T t0 t1, normalizes FMul T [t0; t1].
Proof. intros T t0 t1. normalize_exchange T. Qed.
