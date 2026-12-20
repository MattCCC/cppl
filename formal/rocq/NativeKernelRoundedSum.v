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


Abbreviation rounded_sum_id := (here "floating::Evaluator::kadd_ord") (only parsing).

Definition rounded_sum_code (E : platform) :
    (positive -> list rv -> exec rv) -> rv -> rv -> rv -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun p a1 a2 a3 a4 a5 a6 a7 => kernel_body E (kernel E) rounded_sum_id [p;a1;a2;a3;a4;a5;a6;a7]) in
        abstract_finish src E).

Lemma captured_rounded_sum : forall E p a1 a2 a3 a4 a5 a6 a7,
  rounded_sum_code E (kernel E) p a1 a2 a3 a4 a5 a6 a7 =
  kernel_body E (kernel E) rounded_sum_id [p;a1;a2;a3;a4;a5;a6;a7].
Proof. reflexivity. Qed.

Theorem scheduled_rounded_sum : forall pick refuse p a1 a2 a3 a4 a5 a6 a7 k3 k4 k6 k7 F z sa ma qa sb mb qb M k,
  below k M -> gives M (RLoc p) (V_evaluator F) ->
  gives M a1 (VBool z) -> gives M a2 (VBool sa) -> gives M a3 (VInt k3 ma) -> gives M a4 (VInt k4 qa) ->
  gives M a5 (VBool sb) -> gives M a6 (VInt k6 mb) -> gives M a7 (VInt k7 qb) ->
  FloatKernel.operand (model F) ma qa -> FloatKernel.operand (model F) mb qb -> (qb <= qa)%Z ->
  pure (rounded_sum_code refuse (rounding_member pick refuse) (RLoc p) a1 a2 a3 a4 a5 a6 a7) M k
    (yields (VInt (KU 64) (FloatKernel.kadd_ord (model F) z sa ma qa sb mb qb))) nothing.
Proof.
  intros pick refuse p a1 a2 a3 a4 a5 a6 a7 k3 k4 k6 k7 F z sa ma qa sb mb qb M k B T A1 A2 A3 A4 A5 A6 A7
    (Ma & Qa & Na) (Mb & Qb & Nb) Q. this_place.
  pose proof (pow2_pos (qa - qb) ltac:(lia)) as P.
  destruct (Z.leb_spec (qa - qb) (prec (model F) + 2)) as [Near|Far].
  - pose proof (pow2_le (qa - qb) (prec (model F) + 2) ltac:(lia)) as P2.
    pose proof (pow2_le (prec (model F) + 2) 60 ltac:(destruct F; cbn; lia)) as P3.
    pose proof (pow2_le (prec (model F)) 60 ltac:(destruct F; cbn; lia)) as P4.
    assert (BX : (0 <= ma * 2 ^ (qa - qb) < 2 ^ 120)%Z) by (change (2 ^ 120)%Z with (2 ^ 60 * 2 ^ 60)%Z; nia).
    destruct F, sa, sb; numbers; powers; open_finite rounded_sum_code; finite_drive.
    all: leaf; unfold FloatKernel.kadd_ord; cbv zeta; cbn [FloatKernel.signed Bool.eqb]; finish_mods; model_side.
    all: same_args.
  - pose proof (prec_ge_2 (model F)). assert (0 < qa)%Z by lia. specialize (Na ltac:(lia)).
    destruct F, sa, sb; numbers; powers; open_finite rounded_sum_code; finite_drive.
    all: leaf; unfold FloatKernel.kadd_ord; cbv zeta; cbn [FloatKernel.signed Bool.eqb]; finish_mods; model_side.
    all: same_args.
Qed.
