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
  NativeKernelFinishOrders NativeKernelFloatingAddition.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
#[local] Unset Lia Cache.


(* Replace the finish member only.  The captured receiver check and
   the source code constructing the arguments are still evaluated. *)
Definition rounding_member pick E (_ : positive) (args : list rv) :=
  match args with
  | [p;a;q] => finish_with pick E p a q
  | _ => undefined
  end.

Lemma rounding_spec : forall pick E p a q F rs c M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (VBool rs) ->
  gives M q (V_cell c) -> fine (model F) c ->
  pure (rounding_member pick E finish_id [RLoc p; a; q]) M k
    (yields (VInt (KU 64) (FloatKernel.finish (model F) rs c))) nothing.
Proof. exact scheduled_finish. Qed.

Lemma rounding_members : forall pick E p a q F rs n e s M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (VBool rs) ->
  gives M q (VObj C_Cell [(F_n, VInt (KU 128) n); (F_e, VInt (KI 64) e); (F_s, VBool s)]) ->
  fine (model F) (n, e, s) ->
  pure (rounding_member pick E finish_id [RLoc p; a; q]) M k
    (yields (VInt (KU 64) (FloatKernel.finish (model F) rs (n, e, s)))) nothing.
Proof. intros. apply (scheduled_finish pick E p a q F rs (n,e,s)); assumption. Qed.

#[export] Hint Resolve rounding_spec rounding_members : kernel_specs.

Ltac abstract_finish src E :=
  let body := eval residual in src in
  let target := constr:(call_member (kernel E) C_Evaluator finish_id) in
  let lifted := eval pattern target in body in
  lazymatch lifted with ?f _ => exact (fun call => f (call_member call C_Evaluator finish_id)) end.

Ltac open_finite code :=
  lazymatch goal with
  | |- pure ?run ?M ?n ?P ?X =>
      let body := eval lazy beta iota zeta delta [code] in run in
      lazymatch body with
      | context [call_member (rounding_member _ _) _ _] => change (pure body M n P X)
      end
  end.

Ltac rounded_result :=
  lazymatch goal with
  | |- wp (rounding_member _ _ _ _) _ _ _ =>
      eapply wp_pure;
      [solve [eauto with kernel_specs]
      |result_tac; shapes
      |cbv beta; intros; match goal with H : nothing _ |- _ => destruct H end]
  end.

Ltac finite_drive :=
  repeat (repeat (first [rounded_result | braced | aggregate | plain_test | other_match | places | sign_test | spaceship | step | own_part];
                  try converts;
                  try rounded_known; try numbers);
          try tidy; try known_results; try numbers; try powers; try settle_tests;
          try (split_if; try tidy; try (exfalso; first [congruence | lia])));
  try side.
