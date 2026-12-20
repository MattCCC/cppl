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
  NativeKernelFinishOrders NativeKernelFloatingAddition NativeKernelFiniteRoute NativeKernelRoundedCalls NativeKernelRoundedQuotient NativeKernelFloatingFinite.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
#[local] Unset Lia Cache.


Definition round_div_hook_member pick E (_ : positive) (args : list rv) :=
  match args with
  | [a0;a1;a2;a3;a4;a5;a6] => rounded_quotient_code E (rounding_member pick E) a0 a1 a2 a3 a4 a5 a6
  | _ => undefined
  end.

Lemma round_div_hook_member_spec : forall pick refuse p a1 a2 a3 a4 a5 a6 k2 k3 k5 k6 F sx mx qx sy my qy M k,
  below k M -> gives M (RLoc p) (V_evaluator F) ->
  gives M a1 (VBool sx) -> gives M a2 (VInt k2 mx) -> gives M a3 (VInt k3 qx) ->
  gives M a4 (VBool sy) -> gives M a5 (VInt k5 my) -> gives M a6 (VInt k6 qy) ->
  FloatKernel.operand (model F) mx qx -> FloatKernel.operand (model F) my qy ->
  pure (round_div_hook_member pick refuse rounded_quotient_id [RLoc p; a1; a2; a3; a4; a5; a6]) M k
    (yields (VInt (KU 64) (FloatKernel.kdiv_fin (model F) sx mx qx sy my qy))) only_allocation.
Proof. exact scheduled_rounded_quotient. Qed.
#[local] Hint Resolve round_div_hook_member_spec : kernel_specs.

Abbreviation round_div_id := (here "floating::kdiv") (only parsing).

Definition round_div_code (E : platform) :
    (positive -> list rv -> exec rv) -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun z0 z1 z2 => kernel_body E (kernel E) round_div_id [z0;z1;z2]) in
        member_source src E constr:(rounded_quotient_id)).

Lemma captured_round_div : forall E z0 z1 z2,
  round_div_code E (kernel E) z0 z1 z2 =
  kernel_body E (kernel E) round_div_id [z0;z1;z2].
Proof. intros. reflexivity. Qed.

(* A finite division can propagate allocation failure from its source routine. *)
Ltac drive_quotient op :=
  let special dummy := lazymatch goal with
    | |- wp (op _ _ _ _) _ _ _ =>
        eapply wp_pure; [solve [eauto with kernel_specs] | result_tac; shapes
          | cbv beta; intros; try match goal with H : nothing _ |- _ => destruct H end]
    end in
  repeat (repeat (first [special tt | braced | aggregate | plain_test | other_match | places | sign_test | spaceship | step | own_part];
                  try converts; try rounded_known; try numbers);
          try tidy; try known_results; try numbers; try powers; try settle_tests;
          try (split_if; try tidy; try (exfalso; first [congruence | lia])));
  try side.

Theorem scheduled_round_div : forall pick refuse a b c F x y M k,
  below k M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (round_div_code refuse (round_div_hook_member pick refuse) a b c) M k (yields (V_result (FloatKernel.kdiv (model F) x y)))
    only_allocation.
Proof.
  intros pick refuse a b c F x y M k B A1 A2 A3 X Y. pose proof (FloatKernel.operand_view (model F) x) as Ox.
  pose proof (FloatKernel.operand_view (model F) y) as Oy.
  destruct (FloatKernel.classify (model F) x) eqn:Cx, (FloatKernel.classify (model F) y) eqn:Cy;
    try specialize (Ox eq_refl); try specialize (Oy eq_refl).
  all: try pose proof (kdiv_fin_range F (FloatKernel.fsign (model F) x) _ _ (FloatKernel.fsign (model F) y) _ _ Ox Oy) as Rk.
  all: destruct F; numerals; enter_rounded round_div_code round_div_hook_member; repeat bind; drive_quotient round_div_hook_member.
  all: leaf; unfold FloatKernel.kdiv; finish_mods; model_side.
Qed.
