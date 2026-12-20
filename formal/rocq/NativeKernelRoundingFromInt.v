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
  NativeKernelFinishOrders NativeKernelFloatingAddition NativeKernelFiniteRoute NativeKernelRoundedCalls NativeKernelRoundedInteger NativeKernelFloatingArithmetic.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
#[local] Unset Lia Cache.


Definition round_int_hook_member pick E (_ : positive) (args : list rv) :=
  match args with
  | [a0;a1] => rounded_integer_code E (rounding_member pick E) a0 a1
  | _ => undefined
  end.

Lemma round_int_hook_member_spec : forall pick refuse p a F z M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (V_wide z) -> fits_wide z ->
  pure (round_int_hook_member pick refuse rounded_integer_id [RLoc p; a]) M k
    (yields (VInt (KU 64) (FloatKernel.kof_int (model F) z))) nothing.
Proof. exact scheduled_rounded_integer. Qed.
#[local] Hint Resolve round_int_hook_member_spec : kernel_specs.

Abbreviation round_int_id := (here "floating::kof_int") (only parsing).

Definition round_int_code (E : platform) :
    (positive -> list rv -> exec rv) -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun z0 z1 => kernel_body E (kernel E) round_int_id [z0;z1]) in
        member_source src E constr:(rounded_integer_id)).

Lemma captured_round_int : forall E z0 z1,
  round_int_code E (kernel E) z0 z1 =
  kernel_body E (kernel E) round_int_id [z0;z1].
Proof. intros. reflexivity. Qed.

Theorem scheduled_round_int : forall pick refuse a b F z M k,
  below k M -> gives M a (V_fmt F) -> gives M b (V_wide z) -> fits_wide z ->
  pure (round_int_code refuse (round_int_hook_member pick refuse) a b) M k (yields (V_result (FloatKernel.kof_int (model F) z))) nothing.
Proof.
  intros pick refuse a b F z M k B A1 A2 R. pose proof (kof_int_range F z R) as Rk.
  destruct F; numerals; enter_rounded round_int_code round_int_hook_member; repeat bind; drive_rounded round_int_hook_member.
  all: leaf; reflexivity.
Qed.
