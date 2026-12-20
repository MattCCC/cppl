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
  NativeKernelFinishOrders NativeKernelFloatingAddition NativeKernelFiniteRoute NativeKernelRoundedCalls NativeKernelRoundingAdd NativeKernelFloatingArithmetic.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
#[local] Unset Lia Cache.


Definition round_sub_hook_member pick E (_ : positive) (args : list rv) :=
  match args with
  | [a0;a1;a2] => round_add_code E (round_add_hook_member pick E) a0 a1 a2
  | _ => undefined
  end.

Lemma round_sub_hook_member_spec : forall pick refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (round_sub_hook_member pick refuse round_add_id [a; b; c]) M k (yields (V_result (FloatKernel.kadd (model F) x y))) nothing.
Proof. exact scheduled_round_add. Qed.
#[local] Hint Resolve round_sub_hook_member_spec : kernel_specs.

Abbreviation round_sub_id := (here "floating::ksub") (only parsing).

Definition round_sub_code (E : platform) :
    (positive -> list rv -> exec rv) -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun z0 z1 z2 => kernel_body E (kernel E) round_sub_id [z0;z1;z2]) in
        free_source src E constr:(round_add_id)).

Lemma captured_round_sub : forall E z0 z1 z2,
  round_sub_code E (kernel E) z0 z1 z2 =
  kernel_body E (kernel E) round_sub_id [z0;z1;z2].
Proof. intros. reflexivity. Qed.

Theorem scheduled_round_sub : forall pick refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 * FloatEncode.span (model F))%Z ->
  pure (round_sub_code refuse (round_sub_hook_member pick refuse) a b c) M k (yields (V_result (FloatKernel.ksub (model F) x y))) nothing.
Proof.
  intros pick refuse a b c F x y M k B A1 A2 A3 X Y. pose proof (kneg_range (model F) y Y) as R.
  destruct F; numbers; numerals; enter_rounded round_sub_code round_sub_hook_member; repeat bind; drive_rounded round_sub_hook_member.
  all: leaf; reflexivity.
Qed.
