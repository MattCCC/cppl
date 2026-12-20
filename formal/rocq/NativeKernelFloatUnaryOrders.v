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

Theorem nan_with_orders : forall out ins T t,
  normalizes_with out ins IsNan T [t].
Proof. intros out ins T t. scheduled_each T. Qed.

Theorem inf_with_orders : forall out ins T t,
  normalizes_with out ins IsInf T [t].
Proof. intros out ins T t. scheduled_each T. Qed.

Theorem finite_with_orders : forall out ins T t,
  normalizes_with out ins IsFinite T [t].
Proof. intros out ins T t. scheduled_each T. Qed.

Theorem signbit_with_orders : forall out ins T t,
  normalizes_with out ins Signbit T [t].
Proof. intros out ins T t. scheduled_each T. Qed.

Theorem truncation_with_orders : forall out ins T t,
  normalizes_with out ins FTrunc T [t].
Proof. intros out ins T t. scheduled_each T. Qed.

Theorem convert_with_orders : forall out ins T t,
  normalizes_with out ins FConvert T [t].
Proof. intros out ins T t. scheduled_each T. Qed.
