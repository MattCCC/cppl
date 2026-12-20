From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases NativeKernelObservedSlots NativeKernelShortTruth NativeKernelShortEntry NativeKernelAllBinaryEntry NativeKernelReturnCallCases NativeKernelConvertedCall NativeKernelSignedOutcome NativeKernelSignedDivide.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Open Scope Z_scope.
Local Opaque signed_execution.

Section Division.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.
Variable reverse member no_throw : bool.
Variable d : nat.
Variable s : state.

Local Abbreviation run := (fun op x y => signed_execution N global layout E T call reverse member no_throw op x y d s).

Theorem quotient_undefined : forall x y, int_range x -> int_range y ->
  (run BDiv x y = Some Undefined <-> y = 0 \/ x = -2147483648 /\ y = -1).
Proof.
  intros * X Y. rewrite (signed_undefined _ _ _ _ _ _ BDiv x y eq_refl X Y).
  rewrite divide_refusal by assumption. unfold valid_division. lia.
Qed.

Theorem modulo_undefined : forall x y, int_range x -> int_range y ->
  (run BRem x y = Some Undefined <-> y = 0 \/ x = -2147483648 /\ y = -1).
Proof.
  intros * X Y. rewrite (signed_undefined _ _ _ _ _ _ BRem x y eq_refl X Y).
  rewrite remainder_after_division by assumption.
  rewrite <- (quotient_undefined x y X Y), (signed_undefined _ _ _ _ _ _ BDiv x y eq_refl X Y).
  destruct (int_arith BDiv x y); intuition congruence.
Qed.

Theorem quotient_exact : forall x y, int_range x -> int_range y -> valid_division x y ->
  run BDiv x y = int_result s (Z.quot x y).
Proof.
  intros * X Y Valid.
  refine (signed_exact _ _ _ _ _ _ BDiv x y _ eq_refl X Y _ (divide_result _ _ X Y Valid) _ _ _ _ _).
  destruct Valid as [Nonzero Possible]. now apply (proj2 (quotient_fits _ _ X Nonzero)).
Qed.

Theorem modulo_exact : forall x y, int_range x -> int_range y -> valid_division x y ->
  run BRem x y = int_result s (Z.rem x y).
Proof.
  intros * X Y Valid.
  refine (signed_exact _ _ _ _ _ _ BRem x y _ eq_refl X Y _ _ _ _ _ _ _).
  - apply remainder_bounded; [exact Y|exact (proj1 Valid)].
  - rewrite (remainder_after_division x y X Y), (divide_result x y X Y Valid). reflexivity.
Qed.

Theorem reconstruct_signed : forall x y q r, int_range x -> int_range y ->
  run BDiv x y = int_result s q -> run BRem x y = int_result s r ->
  x = y*q+r /\ Z.abs r < Z.abs y /\ (0 <= x -> 0 <= r) /\ (x <= 0 -> r <= 0).
Proof.
  intros * X Y Q R.
  assert (Safe : valid_division x y).
  { assert (Ok : ~ (y = 0 \/ x = -2147483648 /\ y = -1)).
    { rewrite <- (quotient_undefined x y X Y). intros U.
      pose proof (eq_trans (eq_sym Q) U). discriminate. }
    unfold valid_division. lia. }
  pose proof (eq_trans (eq_sym Q) (quotient_exact _ _ X Y Safe)) as Quot.
  pose proof (eq_trans (eq_sym R) (modulo_exact _ _ X Y Safe)) as Rem.
  injection Quot as ->. injection Rem as ->. destruct Safe as [Nonzero _].
  split; [now apply Z.quot_rem|]. split; [now apply Z.rem_bound_abs|].
  split; intros; [apply Z.rem_nonneg|apply Z.rem_nonpos]; assumption.
Qed.

Theorem division_total : forall x y, int_range x -> int_range y ->
  (run BDiv x y = Some Undefined /\ run BRem x y = Some Undefined) \/
  (run BDiv x y = int_result s (Z.quot x y) /\ run BRem x y = int_result s (Z.rem x y)).
Proof.
  intros * X Y. destruct (int_arith BDiv x y) as [v|] eqn:Step.
  - assert (Safe : valid_division x y).
    { pose proof (divide_refusal _ _ X Y) as H. rewrite Step in H.
      unfold valid_division in *. assert (~ ~ (y <> 0 /\ (x <> -2147483648 \/ y <> -1))) by intuition congruence. lia. }
    right. split; [apply quotient_exact|apply modulo_exact]; assumption.
  - apply (proj1 (divide_refusal x y X Y)) in Step. unfold valid_division in Step.
    left. rewrite (quotient_undefined _ _ X Y), (modulo_undefined _ _ X Y). lia.
Qed.
End Division.
