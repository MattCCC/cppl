(* kernel/src/float_terms.cpp: normalize_float_primitive on conversion of an integer. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps NativeKernelFloatFold NativeKernelFloatNormal NativeKernelLiteral.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Lemma of_int_open : forall T t, (forall w s v, t <> Lit w s v) ->
  nfprim FOfInt T [t] = FPrim FOfInt T [t].
Proof. intros [] [] N; try reflexivity. exfalso. eapply N. reflexivity. Qed.

Lemma normalize_of_int : forall T t0, normalizes FOfInt T [t0].
Proof. intros T t0. normalize_start.
  destruct (admit_native_type (encode_native_type T)) as [T'|] eqn:Ad.
  2: { start_parameters; term_run; solve [normalized_error | normalized_raised]. }
  start_parameters; inline_terms; term_run; try solve [normalized_error | normalized_raised].
  (* An open operand remains a primitive. Only an integer literal enters the conversion. *)
  destruct (term_literal_cases t0) as [(w & s & v & ->) | ((i & x & E & Hx) & Mt)].
  2: { eapply (wp_load _ (VAlt i x)); [cbn [memory]; rewrite E; fetch_tac | reflexivity |].
       term_run; try solve [normalized_error | normalized_raised].
       all: rewrite (of_int_open T t0 Mt); normalized_good. }
  destruct T as [w' s'|i us|U k|G].
  1-3: solve [term_run; try solve [normalized_error | normalized_raised]].
  repeat term_step. all: try solve [normalized_raised].
  destruct (int_ty_ok w s) eqn:Ok.
  2: solve [term_run; try solve [normalized_error | normalized_raised]].
  (* Split on the range decision itself. Reducing the integer bounds here
     would expand the evaluator before the representability fact is available. *)
  repeat lazymatch goal with
    | |- wp (if (if representable _ _ _ then _ else _) then _ else _) _ _ _ => fail
    | _ => term_step
    end.
  all: try solve [normalized_raised].
  destruct (representable w (sign_number s) v) eqn:R.
  2: solve [term_run; try solve [normalized_error | normalized_raised]].
  term_run; try solve [normalized_error | normalized_raised].
  all: uncomputed; rewrite ?(representable_twrap w s v R) in *; normalized_good.
Qed.
