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


Abbreviation rounded_product_id := (here "floating::Evaluator::kmul_fin") (only parsing).

Definition rounded_product_code (E : platform) :
    (positive -> list rv -> exec rv) -> rv -> rv -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun p a1 a2 a3 a4 a5 a6 => kernel_body E (kernel E) rounded_product_id [p;a1;a2;a3;a4;a5;a6]) in
        abstract_finish src E).

Lemma captured_rounded_product : forall E p a1 a2 a3 a4 a5 a6,
  rounded_product_code E (kernel E) p a1 a2 a3 a4 a5 a6 =
  kernel_body E (kernel E) rounded_product_id [p;a1;a2;a3;a4;a5;a6].
Proof. reflexivity. Qed.

Theorem scheduled_rounded_product : forall pick refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k,
  below k M -> gives M (RLoc p) (V_evaluator F) ->
  gives M a1 (VBool sx) -> gives M a2 (VInt k2 mx) -> gives M a3 (VInt k3 qx) ->
  gives M a4 (VBool sy) -> gives M a5 (VInt k5 my) -> gives M a6 (VInt k6 qy) ->
  FloatKernel.operand (model F) mx qx -> FloatKernel.operand (model F) my qy ->
  pure (rounded_product_code refuse (rounding_member pick refuse) (RLoc p) a1 a2 a3 a4 a5 a6) M k
    (yields (VInt (KU 64) (FloatKernel.kmul_fin (model F) sx mx qx sy my qy))) nothing.
Proof.
  intros pick refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k B T A1 A2 A3 A4 A5 A6 Ox Oy.
  pose proof (kmul_fin_range F sx mx qx sy my qy Ox Oy) as R. destruct Ox as (Mx & Qx & _), Oy as (My & Qy & _).
  this_place. pose proof (pow2_le (prec (model F)) 60 ltac:(destruct F; cbn; lia)) as P4.
  assert (BX : (0 < mx * my < 2 ^ 120)%Z) by (change (2 ^ 120)%Z with (2 ^ 60 * 2 ^ 60)%Z; nia).
  destruct F, sx, sy; numbers; powers; open_finite rounded_product_code; finite_drive.
  all: leaf; unfold FloatKernel.kmul_fin in *; cbn [xorb] in *; finish_mods; model_side.
Qed.
