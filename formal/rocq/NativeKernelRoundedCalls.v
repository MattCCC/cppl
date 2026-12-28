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
From CppL Require NativeKernelFloatingArithmetic.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
#[local] Unset Lia Cache.


(* The fixed source body chooses the callee and the receiver.
   Substitute only that callback, then discharge its own specification. *)
Ltac member_source src E callee :=
  let body := eval residual in src in
  let target := constr:(call_member (kernel E) C_Evaluator callee) in
  let lifted := eval pattern target in body in
  lazymatch lifted with ?f _ => exact (fun dispatch => f (call_member dispatch C_Evaluator callee)) end.

Ltac free_source src E callee :=
  let body := eval residual in src in
  let target := constr:(kernel E callee) in
  let lifted := eval pattern target in body in
  lazymatch lifted with ?f _ => exact (fun dispatch => f (dispatch callee)) end.

Ltac enter_rounded code op :=
  lazymatch goal with
  | |- pure ?run ?M ?n ?P ?X =>
      let body := eval lazy beta iota zeta delta [code] in run in
      lazymatch body with
      | context [op _ _] => change (pure body M n P X)
      end
  end.

(* Division can propagate allocation failure. Other operations have no exception. *)
Ltac drive_rounded op :=
  let special dummy := lazymatch goal with
    | |- wp (op _ _ _ _) _ _ _ =>
        tidy; known_results; powers; NativeKernelFloatingArithmetic.finite_units;
        eapply wp_pure; [solve [eauto with kernel_specs] | result_tac; shapes
          | cbv beta; intros; try match goal with H : nothing _ |- _ => destruct H end]
    end in
  repeat (repeat (first [special tt | braced | aggregate | plain_test | other_match | places | sign_test | spaceship | step | own_part];
                  try converts; try rounded_known; try numbers);
          try tidy; try known_results; try numbers; try powers; try settle_tests;
          try (split_if; try tidy; try (exfalso; first [congruence | lia])));
  try side.
