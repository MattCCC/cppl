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

Theorem nan_rounded : forall out ins rnd T t,
  normalizes_rounded out ins rnd IsNan T [t].
Proof. intros out ins rnd T t. rounded_each T. Qed.

Theorem inf_rounded : forall out ins rnd T t,
  normalizes_rounded out ins rnd IsInf T [t].
Proof. intros out ins rnd T t. rounded_each T. Qed.

Theorem finite_rounded : forall out ins rnd T t,
  normalizes_rounded out ins rnd IsFinite T [t].
Proof. intros out ins rnd T t. rounded_each T. Qed.

Theorem signbit_rounded : forall out ins rnd T t,
  normalizes_rounded out ins rnd Signbit T [t].
Proof. intros out ins rnd T t. rounded_each T. Qed.

Theorem truncation_rounded : forall out ins rnd T t,
  normalizes_rounded out ins rnd FTrunc T [t].
Proof. intros out ins rnd T t. rounded_each T. Qed.

Theorem convert_rounded : forall out ins rnd T t,
  normalizes_rounded out ins rnd FConvert T [t].
Proof. intros out ins rnd T t. rounded_each T. Qed.
