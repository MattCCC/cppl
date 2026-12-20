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
  NativeKernelLiteralOrder NativeKernelFloatNormal NativeKernelFloatSchedule NativeKernelRoundingPrimitives NativeKernelRoundingFold NativeKernelRoundedNormal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Unset Lia Cache.

Theorem eq_rounded : forall out ins rnd T t u,
  normalizes_rounded out ins rnd FEq T [t;u].
Proof. intros out ins rnd T t u. rounded_each T. Qed.

Theorem lt_rounded : forall out ins rnd T t u,
  normalizes_rounded out ins rnd FLt T [t;u].
Proof. intros out ins rnd T t u. rounded_each T. Qed.

Theorem le_rounded : forall out ins rnd T t u,
  normalizes_rounded out ins rnd FLe T [t;u].
Proof. intros out ins rnd T t u. rounded_each T. Qed.

Theorem unord_rounded : forall out ins rnd T t u,
  normalizes_rounded out ins rnd FUnord T [t;u].
Proof. intros out ins rnd T t u. rounded_each T. Qed.
