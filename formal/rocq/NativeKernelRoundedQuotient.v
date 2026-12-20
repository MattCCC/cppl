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


Abbreviation rounded_quotient_id := (here "floating::Evaluator::kdiv_fin") (only parsing).

Definition rounded_quotient_code (E : platform) :
    (positive -> list rv -> exec rv) -> rv -> rv -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun p a1 a2 a3 a4 a5 a6 => kernel_body E (kernel E) rounded_quotient_id [p;a1;a2;a3;a4;a5;a6]) in
        abstract_finish src E).

Lemma captured_rounded_quotient : forall E p a1 a2 a3 a4 a5 a6,
  rounded_quotient_code E (kernel E) p a1 a2 a3 a4 a5 a6 =
  kernel_body E (kernel E) rounded_quotient_id [p;a1;a2;a3;a4;a5;a6].
Proof. reflexivity. Qed.

Theorem scheduled_rounded_quotient : forall pick refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k,
  below k M -> gives M (RLoc p) (V_evaluator F) ->
  gives M a1 (VBool sx) -> gives M a2 (VInt k2 mx) -> gives M a3 (VInt k3 qx) ->
  gives M a4 (VBool sy) -> gives M a5 (VInt k5 my) -> gives M a6 (VInt k6 qy) ->
  FloatKernel.operand (model F) mx qx -> FloatKernel.operand (model F) my qy ->
  pure (rounded_quotient_code refuse (rounding_member pick refuse) (RLoc p) a1 a2 a3 a4 a5 a6) M k
    (yields (VInt (KU 64) (FloatKernel.kdiv_fin (model F) sx mx qx sy my qy))) only_allocation.
Proof.
  intros pick refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k B T A1 A2 A3 A4 A5 A6 Ox Oy.
  pose proof (kdiv_fin_range F sx mx qx sy my qy Ox Oy) as R.
  pose proof Ox as (Mx & Qx & _). pose proof Oy as (My & Qy & _).
  pose proof (quotient_wide (model F) mx my ltac:(lia) ltac:(lia)) as Wq.
  pose proof (FloatKernel.kdiv_width (model F) mx my ltac:(lia) ltac:(lia)) as [W1 W2].
  pose proof (Z.log2_nonneg mx). pose proof (Z.log2_nonneg my).
  assert (Lx : (Z.log2 mx < prec (model F))%Z) by (apply Z.log2_lt_pow2; lia).
  assert (Ly : (Z.log2 my < prec (model F))%Z) by (apply Z.log2_lt_pow2; lia).
  pose proof (pow2_pos (prec (model F) + 1 + Z.log2 my - Z.log2 mx) ltac:(lia)).
  pose proof (Z.div_pos (mx * 2 ^ (prec (model F) + 1 + Z.log2 my - Z.log2 mx)) my ltac:(nia) ltac:(lia)).
  pose proof (Z.mod_pos_bound (mx * 2 ^ (prec (model F) + 1 + Z.log2 my - Z.log2 mx)) my ltac:(lia)).
  pose proof (Z.quot_div_nonneg (mx * 2 ^ (prec (model F) + 1 + Z.log2 my - Z.log2 mx)) my ltac:(nia) ltac:(lia)) as Dq.
  pose proof (Z.rem_mod_nonneg (mx * 2 ^ (prec (model F) + 1 + Z.log2 my - Z.log2 mx)) my ltac:(nia) ltac:(lia)) as Dr.
  pose proof (Z.div_mul mx (2 ^ (prec (model F) + 1 + Z.log2 my - Z.log2 mx)) ltac:(lia)).
  pose proof (pow2_le (2 * prec (model F) + 1) 120 ltac:(destruct F; cbn; lia)) as P4.
  this_place. destruct F, sx, sy; numbers; powers; open_finite rounded_quotient_code; finite_drive.
  all: leaf; unfold FloatKernel.kdiv_fin; cbv zeta; rewrite ?Dq, ?Dr; cbn [xorb]; finish_mods; model_side.
Qed.
