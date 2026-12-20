From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases NativeKernelObservedSlots NativeKernelShortTruth NativeKernelShortEntry NativeKernelAllBinaryEntry NativeKernelReturnCallCases NativeKernelConvertedCall NativeKernelSignedOutcome.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Open Scope Z_scope.

Definition predicate_answer op (x y : Z) :=
  match op with
  | BEq => Some (x =? y) | BNe => Some (negb (x =? y))
  | BLt => Some (x <? y) | BLe => Some (x <=? y)
  | BGt => Some (y <? x) | BGe => Some (y <=? x)
  | BLogAnd => Some (negb (x =? 0) && negb (y =? 0))%bool
  | BLogOr => Some (negb (x =? 0) || negb (y =? 0))%bool
  | _ => None
  end.

Lemma int_equality : forall x y, int_range x -> int_range y ->
  equality (VInt (KI 32) x) (VInt (KI 32) y) = NativeCxxMachine.ret (x =? y).
Proof.
  intros * X Y. cbn [equality arith].
  change (both (KI 32) (KI 32)) with (Some (KI 32)). cbn beta iota zeta.
  rewrite (signed_ready x X),(signed_ready y Y). destruct (x =? y); reflexivity.
Qed.

Lemma signed_predicate_value : forall E layout op x y c, int_range x -> int_range y ->
  predicate_answer op x y = Some c ->
  int_operation E layout (RInt (KI 32)) op (KI 32) x (KI 32) y =
    NativeCxxMachine.ret (RVal (VInt (KI 32) (Z.b2z c))).
Proof.
  intros * X Y Pred. destruct op; try discriminate; cbn [predicate_answer] in Pred;
    inversion Pred; subst; cbn [int_operation]; try unfold compute_return; cbn [binary];
    try rewrite (int_equality x y X Y);
    try (cbn [arith]; change (both (KI 32) (KI 32)) with (Some (KI 32));
      cbn beta iota zeta; rewrite (signed_ready x X),(signed_ready y Y));
    try (destruct (x =? y); reflexivity);
    match goal with |- _ = NativeCxxMachine.ret (RVal (VInt _ (Z.b2z ?test))) =>
      destruct test; reflexivity end.
Qed.

Section Results.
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

Theorem predicate_return : forall op x y c, int_range x -> int_range y ->
  predicate_answer op x y = Some c ->
  run op x y = int_result s (Z.b2z c).
Proof.
  intros * X Y Pred. unfold signed_execution. rewrite signed_call,(signed_ready x X),(signed_ready y Y).
  rewrite (signed_predicate_value E layout op x y c X Y Pred). destruct no_throw; reflexivity.
Qed.

Local Opaque signed_execution.

Theorem predicate_exact : forall op x y c r, int_range x -> int_range y ->
  predicate_answer op x y = Some c ->
  (run op x y = int_result s r <-> r = Z.b2z c).
Proof.
  intros * X Y Pred. cbn beta. rewrite (predicate_return _ _ _ _ X Y Pred).
  split; [intros H; now injection H|intros ->; reflexivity].
Qed.

Theorem equals_one : forall x y, int_range x -> int_range y ->
  (run BEq x y = int_result s 1 <-> x = y).
Proof.
  intros * X Y. rewrite (predicate_exact BEq x y (x =? y) 1 X Y eq_refl).
  destruct (Z.eqb_spec x y); cbn [Z.b2z]; intuition congruence.
Qed.

Theorem less_one : forall x y, int_range x -> int_range y ->
  (run BLt x y = int_result s 1 <-> x < y).
Proof.
  intros * X Y. rewrite (predicate_exact BLt x y (x <? y) 1 X Y eq_refl).
  destruct (Z.ltb_spec x y); cbn [Z.b2z]; lia.
Qed.

Theorem conjunction_one : forall x y, int_range x -> int_range y ->
  (run BLogAnd x y = int_result s 1 <-> x <> 0 /\ y <> 0).
Proof.
  intros * X Y.
  rewrite (predicate_exact BLogAnd x y (negb (x =? 0) && negb (y =? 0))%bool 1 X Y eq_refl).
  destruct (Z.eqb_spec x 0),(Z.eqb_spec y 0); cbn [andb negb Z.b2z]; intuition congruence.
Qed.

Theorem disjunction_zero : forall x y, int_range x -> int_range y ->
  (run BLogOr x y = int_result s 0 <-> x = 0 /\ y = 0).
Proof.
  intros * X Y.
  rewrite (predicate_exact BLogOr x y (negb (x =? 0) || negb (y =? 0))%bool 0 X Y eq_refl).
  destruct (Z.eqb_spec x 0),(Z.eqb_spec y 0); cbn [orb negb Z.b2z]; intuition congruence.
Qed.
End Results.
