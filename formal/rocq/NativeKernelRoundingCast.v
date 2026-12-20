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
  NativeKernelFinishOrders NativeKernelFloatingAddition NativeKernelFiniteRoute NativeKernelRoundedCalls NativeKernelRoundedConversion NativeKernelFloatingArithmetic.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
#[local] Unset Lia Cache.


Definition round_cast_hook_member pick E (_ : positive) (args : list rv) :=
  match args with
  | [a0;a1;a2;a3;a4] => rounded_conversion_code E (rounding_member pick E) a0 a1 a2 a3 a4
  | _ => undefined
  end.

Lemma round_cast_hook_member_spec : forall pick refuse p a1 a2 a3 a4 k3 k4 F G s m q M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a1 (V_fmt G) ->
  gives M a2 (VBool s) -> gives M a3 (VInt k3 m) -> gives M a4 (VInt k4 q) ->
  FloatKernel.operand (model G) m q ->
  pure (round_cast_hook_member pick refuse rounded_conversion_id [RLoc p; a1; a2; a3; a4]) M k
    (yields (VInt (KU 64) (FloatKernel.kconvert_fin (model G) (model F) s m q))) nothing.
Proof. exact scheduled_rounded_conversion. Qed.
#[local] Hint Resolve round_cast_hook_member_spec : kernel_specs.

Abbreviation round_cast_id := (here "floating::kconvert") (only parsing).

Definition round_cast_code (E : platform) :
    (positive -> list rv -> exec rv) -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun z0 z1 z2 => kernel_body E (kernel E) round_cast_id [z0;z1;z2]) in
        member_source src E constr:(rounded_conversion_id)).

Lemma captured_round_cast : forall E z0 z1 z2,
  round_cast_code E (kernel E) z0 z1 z2 =
  kernel_body E (kernel E) round_cast_id [z0;z1;z2].
Proof. intros. reflexivity. Qed.

Theorem scheduled_round_cast : forall pick refuse a b c G F x M k,
  below k M -> gives M a (V_fmt G) -> gives M b (V_fmt F) -> gives M c (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (round_cast_code refuse (round_cast_hook_member pick refuse) a b c) M k
    (yields (V_result (FloatKernel.kconvert (model G) (model F) x))) nothing.
Proof.
  intros pick refuse a b c G F x M k B A1 A2 A3 X. pose proof (FloatKernel.operand_view (model G) x) as Ox.
  destruct (FloatKernel.classify (model G) x) eqn:Cx; try specialize (Ox eq_refl).
  all: try pose proof (kconvert_fin_range G F (FloatKernel.fsign (model G) x) _ _ Ox) as Rk.
  all: destruct G, F; numerals; enter_rounded round_cast_code round_cast_hook_member; repeat bind; drive_rounded round_cast_hook_member.
  all: leaf; unfold FloatKernel.kconvert; finish_mods; model_side.
Qed.
