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
  NativeKernelFinishOrders NativeKernelFloatingAddition NativeKernelFiniteRoute NativeKernelRoundedCalls NativeKernelRoundedProduct NativeKernelFloatingFinite.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
#[local] Unset Lia Cache.


Definition round_mul_hook_member pick E (_ : positive) (args : list rv) :=
  match args with
  | [a0;a1;a2;a3;a4;a5;a6] => rounded_product_code E (rounding_member pick E) a0 a1 a2 a3 a4 a5 a6
  | _ => undefined
  end.

Lemma round_mul_hook_member_spec : forall pick refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k,
  below k M -> gives M (RLoc p) (V_evaluator F) ->
  gives M a1 (VBool sx) -> gives M a2 (VInt k2 mx) -> gives M a3 (VInt k3 qx) ->
  gives M a4 (VBool sy) -> gives M a5 (VInt k5 my) -> gives M a6 (VInt k6 qy) ->
  FloatKernel.operand (model F) mx qx -> FloatKernel.operand (model F) my qy ->
  pure (round_mul_hook_member pick refuse rounded_product_id [RLoc p; a1; a2; a3; a4; a5; a6]) M k
    (yields (VInt (KU 64) (FloatKernel.kmul_fin (model F) sx mx qx sy my qy))) nothing.
Proof. exact scheduled_rounded_product. Qed.
#[local] Hint Resolve round_mul_hook_member_spec : kernel_specs.

Abbreviation round_mul_id := (here "floating::kmul") (only parsing).

Definition round_mul_code (E : platform) :
    (positive -> list rv -> exec rv) -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun z0 z1 z2 => kernel_body E (kernel E) round_mul_id [z0;z1;z2]) in
        member_source src E constr:(rounded_product_id)).

Lemma captured_round_mul : forall E z0 z1 z2,
  round_mul_code E (kernel E) z0 z1 z2 =
  kernel_body E (kernel E) round_mul_id [z0;z1;z2].
Proof. intros. reflexivity. Qed.

Theorem scheduled_round_mul : forall pick refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (round_mul_code refuse (round_mul_hook_member pick refuse) a b c) M k (yields (V_result (FloatKernel.kmul (model F) x y))) nothing.
Proof.
  intros pick refuse a b c F x y M k B A1 A2 A3 X Y. pose proof (FloatKernel.operand_view (model F) x) as Ox.
  pose proof (FloatKernel.operand_view (model F) y) as Oy.
  destruct (FloatKernel.classify (model F) x) eqn:Cx, (FloatKernel.classify (model F) y) eqn:Cy;
    try specialize (Ox eq_refl); try specialize (Oy eq_refl).
  all: try pose proof (kmul_fin_range F (FloatKernel.fsign (model F) x) _ _ (FloatKernel.fsign (model F) y) _ _ Ox Oy) as Rk.
  all: destruct F; numerals; enter_rounded round_mul_code round_mul_hook_member; repeat bind; drive_rounded round_mul_hook_member.
  all: leaf; unfold FloatKernel.kmul; finish_mods; model_side.
Qed.
