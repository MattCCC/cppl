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
  NativeKernelFinishOrders NativeKernelFloatingAddition NativeKernelFiniteRoute NativeKernelRoundedCalls NativeKernelRoundedSum.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
#[local] Unset Lia Cache.


Definition add_finite_hook_member pick E (_ : positive) (args : list rv) :=
  match args with
  | [a0;a1;a2;a3;a4;a5;a6;a7] => rounded_sum_code E (rounding_member pick E) a0 a1 a2 a3 a4 a5 a6 a7
  | _ => undefined
  end.

Lemma add_finite_hook_member_spec : forall pick refuse p a1 a2 a3 a4 a5 a6 a7 k3 k4 k6 k7 F z sa ma qa sb mb qb M k,
  below k M -> gives M (RLoc p) (V_evaluator F) ->
  gives M a1 (VBool z) -> gives M a2 (VBool sa) -> gives M a3 (VInt k3 ma) -> gives M a4 (VInt k4 qa) ->
  gives M a5 (VBool sb) -> gives M a6 (VInt k6 mb) -> gives M a7 (VInt k7 qb) ->
  FloatKernel.operand (model F) ma qa -> FloatKernel.operand (model F) mb qb -> (qb <= qa)%Z ->
  pure (add_finite_hook_member pick refuse rounded_sum_id [RLoc p; a1; a2; a3; a4; a5; a6; a7]) M k
    (yields (VInt (KU 64) (FloatKernel.kadd_ord (model F) z sa ma qa sb mb qb))) nothing.
Proof. exact scheduled_rounded_sum. Qed.
#[local] Hint Resolve add_finite_hook_member_spec : kernel_specs.

Abbreviation add_finite_id := (here "floating::Evaluator::kadd_fin") (only parsing).

Definition add_finite_code (E : platform) :
    (positive -> list rv -> exec rv) -> rv -> rv -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun z0 z1 z2 z3 z4 z5 z6 => kernel_body E (kernel E) add_finite_id [z0;z1;z2;z3;z4;z5;z6]) in
        member_source src E constr:(rounded_sum_id)).

Lemma captured_add_finite : forall E z0 z1 z2 z3 z4 z5 z6,
  add_finite_code E (kernel E) z0 z1 z2 z3 z4 z5 z6 =
  kernel_body E (kernel E) add_finite_id [z0;z1;z2;z3;z4;z5;z6].
Proof. intros. reflexivity. Qed.

Theorem scheduled_add_finite : forall pick refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k,
  below k M -> gives M (RLoc p) (V_evaluator F) ->
  gives M a1 (VBool sx) -> gives M a2 (VInt k2 mx) -> gives M a3 (VInt k3 qx) ->
  gives M a4 (VBool sy) -> gives M a5 (VInt k5 my) -> gives M a6 (VInt k6 qy) ->
  FloatKernel.operand (model F) mx qx -> FloatKernel.operand (model F) my qy ->
  pure (add_finite_code refuse (add_finite_hook_member pick refuse) (RLoc p) a1 a2 a3 a4 a5 a6) M k
    (yields (VInt (KU 64) (FloatKernel.kadd_fin (model F) sx mx qx sy my qy))) nothing.
Proof.
  intros pick refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k B T A1 A2 A3 A4 A5 A6 Ox Oy.
  pose proof Ox as (Mx & Qx & _). pose proof Oy as (My & Qy & _). this_place.
  destruct (Z.ltb_spec qx qy) as [L|L].
  - pose proof (kadd_ord_range F (sx && sy) sy my qy sx mx qx Oy Ox ltac:(lia)) as R.
    destruct F, sx, sy; cbn [andb] in R |- *; numbers; enter_rounded add_finite_code add_finite_hook_member; drive_rounded add_finite_hook_member.
    all: leaf; unfold FloatKernel.kadd_fin; model_side.
  - pose proof (kadd_ord_range F (sx && sy) sx mx qx sy my qy Ox Oy ltac:(lia)) as R.
    destruct F, sx, sy; cbn [andb] in R |- *; numbers; enter_rounded add_finite_code add_finite_hook_member; drive_rounded add_finite_hook_member.
    all: leaf; unfold FloatKernel.kadd_fin; model_side.
Qed.
