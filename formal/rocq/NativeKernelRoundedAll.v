(* All source operation tags, including malformed arities. Selection
   at calls in the normalizer is independent from selection in fold. *)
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
  NativeKernelLiteralOrder NativeKernelFloatNormal NativeKernelExchangeOrder NativeKernelFloatSchedule NativeKernelRoundingPrimitives NativeKernelRoundingFold NativeKernelRoundedNormal
  NativeKernelRoundedInput NativeKernelRoundedUnary NativeKernelRoundedBinary
  NativeKernelRoundedComparison.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Unset Lia Cache.

Theorem all_rounded : forall out ins rnd o T ts, normalizes_rounded out ins rnd o T ts.
Proof.
  intros out ins rnd o T ts.
  destruct (Nat.eq_dec (List.length ts) (float_arity (fop_number o))) as [L|L];
    [|exact (invalid_arity_rounded out ins rnd o T ts L)].
  destruct o; destruct ts as [|t0 [|t1 [|t2 ts]]]; cbn in L; try discriminate L.
  all: first [ apply negate_rounded | apply from_integer_rounded | apply nan_rounded |
    apply inf_rounded | apply finite_rounded | apply signbit_rounded |
    apply truncation_rounded | apply convert_rounded | apply eq_rounded |
    apply lt_rounded | apply le_rounded | apply unord_rounded |
    apply add_rounded | apply subtract_rounded | apply multiply_rounded |
    apply divide_rounded ].
Qed.

Definition rounded_dispatch out ins rnd E i :=
  if Pos.eqb i primitive_float then
    fun args => match args with
    | [a;b;c] => rounded_normal out ins rnd E a b c
    | _ => undefined
    end
  else kernel E i.

Theorem rounded_contract : forall out ins rnd o T ts,
  float_normal_contract o T ts (rounded_dispatch out ins rnd).
Proof. intros. exact (all_rounded out ins rnd o T ts). Qed.

Theorem rounded_other : forall out ins rnd E i, i <> primitive_float ->
  rounded_dispatch out ins rnd E i = kernel E i.
Proof. intros * Other. unfold rounded_dispatch. now rewrite (proj2 (Pos.eqb_neq _ _) Other). Qed.
