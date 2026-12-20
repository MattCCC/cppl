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
  NativeKernelFinishOrders NativeKernelFloatingAddition NativeKernelFiniteRoute.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
#[local] Unset Lia Cache.


Abbreviation rounded_integer_id := (here "floating::Evaluator::kof_int") (only parsing).

Definition rounded_integer_code (E : platform) :
    (positive -> list rv -> exec rv) -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun p a1 => kernel_body E (kernel E) rounded_integer_id [p;a1]) in
        abstract_finish src E).

Lemma captured_rounded_integer : forall E p a1,
  rounded_integer_code E (kernel E) p a1 =
  kernel_body E (kernel E) rounded_integer_id [p;a1].
Proof. intros. reflexivity. Qed.

Theorem scheduled_rounded_integer : forall pick refuse p a F z M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (V_wide z) -> fits_wide z ->
  pure (rounded_integer_code refuse (rounding_member pick refuse) (RLoc p) a) M k
    (yields (VInt (KU 64) (FloatKernel.kof_int (model F) z))) nothing.
Proof.
  intros pick refuse p a F z M k B T A R. this_place. pose proof (kof_int_range F z R) as Rk. unfold fits_wide in R.
  destruct (Z.ltb_spec z 0) as [Neg|Pos].
  - pose proof (Z.mod_unique z (2 ^ 128) (-1) (z + 2 ^ 128) ltac:(lia) ltac:(lia)) as Zm.
    destruct F; numbers; powers; open_finite rounded_integer_code; finite_drive.
    all: leaf; unfold FloatKernel.kof_int; finish_mods; model_side; same_args.
  - destruct F; numbers; powers; open_finite rounded_integer_code; finite_drive.
    all: leaf; unfold FloatKernel.kof_int; finish_mods; model_side; same_args.
Qed.
