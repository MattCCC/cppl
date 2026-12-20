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


Abbreviation rounded_conversion_id := (here "floating::Evaluator::kconvert_fin") (only parsing).

Definition rounded_conversion_code (E : platform) :
    (positive -> list rv -> exec rv) -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun p a1 a2 a3 a4 => kernel_body E (kernel E) rounded_conversion_id [p;a1;a2;a3;a4]) in
        abstract_finish src E).

Lemma captured_rounded_conversion : forall E p a1 a2 a3 a4,
  rounded_conversion_code E (kernel E) p a1 a2 a3 a4 =
  kernel_body E (kernel E) rounded_conversion_id [p;a1;a2;a3;a4].
Proof. reflexivity. Qed.

Theorem scheduled_rounded_conversion : forall pick refuse p a1 a2 a3 a4 k3 k4 F G s m q M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a1 (V_fmt G) ->
  gives M a2 (VBool s) -> gives M a3 (VInt k3 m) -> gives M a4 (VInt k4 q) ->
  FloatKernel.operand (model G) m q ->
  pure (rounded_conversion_code refuse (rounding_member pick refuse) (RLoc p) a1 a2 a3 a4) M k
    (yields (VInt (KU 64) (FloatKernel.kconvert_fin (model G) (model F) s m q))) nothing.
Proof.
  intros pick refuse p a1 a2 a3 a4 k3 k4 F G s m q M k B T A1 A2 A3 A4 O. this_place.
  pose proof (kconvert_fin_range G F s m q O) as R. destruct O as (Hm & Hq & _).
  destruct F, G; numbers; powers; open_finite rounded_conversion_code; finite_drive.
  all: leaf; unfold FloatKernel.kconvert_fin; finish_mods; model_side.
Qed.
