From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps.
From CppL Require Import NativeKernelFloatFold.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair
  NativeKernelLiteralOrder NativeKernelFloatNormal NativeKernelFloatSchedule NativeKernelRoundingPrimitives NativeKernelRoundingFold NativeKernelRoundedNormal NativeKernelFloatNormalFromInt NativeKernelLiteral.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Unset Lia Cache.

Theorem invalid_arity_rounded : forall out ins rnd o T ts,
  List.length ts <> float_arity (fop_number o) -> normalizes_rounded out ins rnd o T ts.
Proof.
  intros out ins rnd o T ts L.
  assert (Fo : fits_byte (fop_number o)) by (destruct o; unfold fits_byte; cbn; lia).
  normalize_start. all: destruct (admit_native_type (encode_native_type T)) as [T'|] eqn:Ad.
  all: rounded_parameters; rounded_run; solve [normalized_error | normalized_raised].
Qed.

Theorem from_integer_rounded : forall out ins rnd T t0, normalizes_rounded out ins rnd FOfInt T [t0].
Proof. intros out ins rnd T t0. normalize_start.
  destruct (admit_native_type (encode_native_type T)) as [T'|] eqn:Ad.
  2: { rounded_parameters; rounded_run; solve [normalized_error | normalized_raised]. }
  rounded_parameters; inline_terms; rounded_run; try solve [normalized_error | normalized_raised].
  (* An open operand remains a primitive. Only an integer literal enters the conversion. *)
  all: destruct (term_literal_cases t0) as [(w & s & v & ->) | ((i & x & E & Hx) & Mt)];
    [|eapply (wp_load _ (VAlt i x)); [cbn [memory]; rewrite E; fetch_tac | reflexivity |];
      rounded_run; try solve [normalized_error | normalized_raised];
      rewrite (of_int_open T t0 Mt); normalized_good].
  all: destruct T as [w' s'|i us|U k|G];
    [solve [rounded_run; try solve [normalized_error | normalized_raised]]
    |solve [rounded_run; try solve [normalized_error | normalized_raised]]
    |solve [rounded_run; try solve [normalized_error | normalized_raised]]|].
  all: repeat rounded_term_step. all: try solve [normalized_raised].
  all: destruct (int_ty_ok w s) eqn:Ok;
    [|solve [rounded_run; try solve [normalized_error | normalized_raised]]].
  (* Split on the range decision itself. Reducing the integer bounds here
     would expand the evaluator before the representability fact is available. *)
  all: repeat lazymatch goal with
    | |- wp (if (if representable _ _ _ then _ else _) then _ else _) _ _ _ => fail
    | _ => rounded_term_step
    end.
  all: try solve [normalized_raised].
  all: destruct (representable w (sign_number s) v) eqn:R;
    rounded_run; try solve [normalized_error | normalized_raised].
  all: uncomputed; rewrite ?(representable_twrap w s v R) in *; normalized_good.
Qed.
