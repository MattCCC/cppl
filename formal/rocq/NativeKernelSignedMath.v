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

Inductive word_expression : binop -> (Z -> Z -> Z) -> Prop :=
| expression_add : word_expression BAdd Z.add
| expression_sub : word_expression BSub Z.sub
| expression_mul : word_expression BMul Z.mul
| expression_and : word_expression BAnd Z.land
| expression_or : word_expression BOr Z.lor
| expression_xor : word_expression BXor Z.lxor.

Lemma expression_arith : forall op f, word_expression op f -> via_arith op = true.
Proof. intros * Cases. destruct Cases; reflexivity. Qed.

Lemma expression_repr : forall op f, word_expression op f ->
  forall x y, int_range x -> int_range y ->
  int_arith op x y = represent (KI 32) (f x y).
Proof.
  intros * Cases x y X Y. pose proof (signed_ready x X) as A. pose proof (signed_ready y Y) as B.
  destruct Cases; unfold int_arith; cbn [arith]; change (both (KI 32) (KI 32)) with (Some (KI 32));
    cbn beta iota zeta; now rewrite A,B.
Qed.

Lemma signed_repr_none : forall x, represent (KI 32) x = None <-> ~ int_range x.
Proof.
  intro x. unfold int_range. rewrite <- signed_width. cbn [represent].
  destruct (in_kind (KI 32) x); intuition congruence.
Qed.

Lemma signed_repr_exact : forall x, int_range x -> represent (KI 32) x = Some (KI 32,x).
Proof. intros * X. apply represent_in_kind. now apply signed_width. Qed.

Local Opaque signed_execution.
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

Theorem expression_exact : forall op f x y, word_expression op f ->
  int_range x -> int_range y -> int_range (f x y) ->
  run op x y = int_result s (f x y).
Proof.
  intros * Cases X Y Good. eapply signed_exact; try eassumption.
  - exact (expression_arith _ _ Cases).
  - rewrite (expression_repr op f Cases x y X Y). now apply signed_repr_exact.
Qed.

Theorem expression_failure : forall op f x y, word_expression op f ->
  int_range x -> int_range y ->
  (run op x y = Some Undefined <-> ~ int_range (f x y)).
Proof.
  intros * Cases X Y.
  rewrite (signed_undefined _ _ _ _ _ _ _ _ _ (expression_arith _ _ Cases) X Y).
  rewrite (expression_repr op f Cases x y X Y). apply signed_repr_none.
Qed.

Theorem expression_checked : forall op f x y, word_expression op f ->
  int_range x -> int_range y ->
  (run op x y = int_result s (f x y) <-> int_range (f x y)).
Proof.
  intros * Cases X Y. split; [|apply expression_exact; assumption].
  intro Result. destruct (in_kind (KI 32) (f x y)) eqn:Test.
  - now apply signed_width.
  - assert (Bad : ~ int_range (f x y)) by (unfold int_range; rewrite <- signed_width; congruence).
    pose proof (proj2 (expression_failure _ _ _ _ Cases X Y) Bad) as Err.
    pose proof (eq_trans (eq_sym Result) Err) as Impossible. discriminate.
Qed.

Theorem sum_checked : forall x y, int_range x -> int_range y ->
  (run BAdd x y = int_result s (x+y)%Z <-> (-2147483648 - x <= y < 2147483648 - x)%Z).
Proof.
  intros * X Y. rewrite (expression_checked _ _ _ _ expression_add X Y). unfold int_range. lia.
Qed.

Theorem difference_checked : forall x y, int_range x -> int_range y ->
  (run BSub x y = int_result s (x-y)%Z <-> (x - 2147483648 < y <= x + 2147483648)%Z).
Proof.
  intros * X Y. rewrite (expression_checked _ _ _ _ expression_sub X Y). unfold int_range. lia.
Qed.

Theorem product_checked : forall x y, int_range x -> int_range y ->
  (run BMul x y = int_result s (x*y)%Z <-> int_range (x*y)%Z).
Proof. intros. exact (expression_checked _ _ _ _ expression_mul H H0). Qed.

Theorem square_checked : forall x, int_range x ->
  (run BMul x x = int_result s (x*x)%Z <-> (-46340 <= x <= 46340)%Z).
Proof. intros * X. rewrite product_checked by exact X. unfold int_range. split.
  - intros. destruct (Z_lt_ge_dec x (-46340)), (Z_lt_ge_dec 46340 x); nia.
  - intros. nia. Qed.
End Results.
