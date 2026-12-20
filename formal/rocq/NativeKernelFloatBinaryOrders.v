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
  NativeKernelLiteralOrder NativeKernelFloatNormal NativeKernelFloatSchedule.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Unset Lia Cache.

Theorem add_with_orders : forall out ins T t u,
  normalizes_with out ins FAdd T [t;u].
Proof. intros out ins T t u. scheduled_each T. Qed.

Theorem multiply_with_orders : forall out ins T t u,
  normalizes_with out ins FMul T [t;u].
Proof. intros out ins T t u. scheduled_each T. Qed.

Theorem subtract_with_orders : forall out ins T t u,
  normalizes_with out ins FSub T [t;u].
Proof. intros out ins T t u. scheduled_each T. Qed.

Theorem divide_with_orders : forall out ins T t u,
  normalizes_with out ins FDiv T [t;u].
Proof. intros out ins T t u. scheduled_each T. Qed.
