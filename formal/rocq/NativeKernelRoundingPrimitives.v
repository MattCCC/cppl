From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import FloatRound.
From CppL Require FloatOps FloatEncode FloatCell FloatKernel Semantics.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelLogic NativeKernelTypes.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelFloatingCells NativeKernelNumericResults NativeKernelRoundOrder
  NativeKernelFinishOrders NativeKernelFloating NativeKernelFiniteRoute
  NativeKernelRoundingAdd NativeKernelRoundingSubtract NativeKernelRoundingMultiply
  NativeKernelRoundingDivide NativeKernelRoundingCast NativeKernelRoundingFromInt.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
#[local] Unset Lia Cache.


Definition add_with_rounding pick E (args : list rv) :=
  match args with
  | [a0;a1;a2] => round_add_code E (round_add_hook_member pick E) a0 a1 a2
  | _ => undefined
  end.

Lemma add_with_rounding_spec : forall pick refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (add_with_rounding pick refuse [a; b; c]) M k (yields (V_result (FloatKernel.kadd (model F) x y))) nothing.
Proof. exact scheduled_round_add. Qed.
#[export] Hint Resolve add_with_rounding_spec : kernel_specs.

Definition sub_with_rounding pick E (args : list rv) :=
  match args with
  | [a0;a1;a2] => round_sub_code E (round_sub_hook_member pick E) a0 a1 a2
  | _ => undefined
  end.

Lemma sub_with_rounding_spec : forall pick refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 * FloatEncode.span (model F))%Z ->
  pure (sub_with_rounding pick refuse [a; b; c]) M k (yields (V_result (FloatKernel.ksub (model F) x y))) nothing.
Proof. exact scheduled_round_sub. Qed.
#[export] Hint Resolve sub_with_rounding_spec : kernel_specs.

Definition mul_with_rounding pick E (args : list rv) :=
  match args with
  | [a0;a1;a2] => round_mul_code E (round_mul_hook_member pick E) a0 a1 a2
  | _ => undefined
  end.

Lemma mul_with_rounding_spec : forall pick refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (mul_with_rounding pick refuse [a; b; c]) M k (yields (V_result (FloatKernel.kmul (model F) x y))) nothing.
Proof. exact scheduled_round_mul. Qed.
#[export] Hint Resolve mul_with_rounding_spec : kernel_specs.

Definition div_with_rounding pick E (args : list rv) :=
  match args with
  | [a0;a1;a2] => round_div_code E (round_div_hook_member pick E) a0 a1 a2
  | _ => undefined
  end.

Lemma div_with_rounding_spec : forall pick refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (div_with_rounding pick refuse [a; b; c]) M k (yields (V_result (FloatKernel.kdiv (model F) x y)))
    only_allocation.
Proof. exact scheduled_round_div. Qed.
#[export] Hint Resolve div_with_rounding_spec : kernel_specs.

Definition cast_with_rounding pick E (args : list rv) :=
  match args with
  | [a0;a1;a2] => round_cast_code E (round_cast_hook_member pick E) a0 a1 a2
  | _ => undefined
  end.

Lemma cast_with_rounding_spec : forall pick refuse a b c G F x M k,
  below k M -> gives M a (V_fmt G) -> gives M b (V_fmt F) -> gives M c (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (cast_with_rounding pick refuse [a; b; c]) M k
    (yields (V_result (FloatKernel.kconvert (model G) (model F) x))) nothing.
Proof. exact scheduled_round_cast. Qed.
#[export] Hint Resolve cast_with_rounding_spec : kernel_specs.

Definition int_with_rounding pick E (args : list rv) :=
  match args with
  | [a0;a1] => round_int_code E (round_int_hook_member pick E) a0 a1
  | _ => undefined
  end.

Lemma int_with_rounding_spec : forall pick refuse a b F z M k,
  below k M -> gives M a (V_fmt F) -> gives M b (V_wide z) -> fits_wide z ->
  pure (int_with_rounding pick refuse [a; b]) M k (yields (V_result (FloatKernel.kof_int (model F) z))) nothing.
Proof. exact scheduled_round_int. Qed.
#[export] Hint Resolve int_with_rounding_spec : kernel_specs.
