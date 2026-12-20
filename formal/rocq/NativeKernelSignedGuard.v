From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases NativeKernelObservedSlots NativeKernelShortTruth NativeKernelShortEntry NativeKernelAllBinaryEntry NativeKernelReturnCallCases NativeKernelConvertedCall NativeKernelSignedOutcome NativeKernelSignedMath NativeKernelSignedDivide NativeKernelSignedDivideCall NativeKernelSignedShift NativeKernelSignedBits NativeKernelSignedPredicate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Open Scope Z_scope.
Local Opaque signed_execution.

(* The model treats a comparison category separately from integers.
   A direct return of <=> cannot be used for this int result type. *)
Definition division_guard x y :=
  (negb (y =? 0) && negb ((x =? -2147483648) && (y =? -1)))%bool.

Definition permitted_int op x y :=
  match op with
  | BAdd => in_kind (KI 32) (x+y)
  | BSub => in_kind (KI 32) (x-y)
  | BMul => in_kind (KI 32) (x*y)
  | BDiv | BRem => division_guard x y
  | BShl | BShr => ((0 <=? y) && (y <? 32))%bool
  | BSpaceship => false
  | _ => true
  end.

Definition mathematical_int op x y :=
  match op with
  | BAdd => x+y | BSub => x-y | BMul => x*y
  | BDiv => Z.quot x y | BRem => Z.rem x y
  | BShl => convert (KI 32) (x * 2^y)
  | BShr => x / 2^y
  | BAnd => Z.land x y | BOr => Z.lor x y | BXor => Z.lxor x y
  | _ => match predicate_answer op x y with Some c => Z.b2z c | None => 0 end
  end.

Lemma division_guard_correct : forall x y, division_guard x y = true <-> valid_division x y.
Proof.
  intros. unfold division_guard,valid_division.
  destruct (Z.eqb_spec y 0),(Z.eqb_spec x (-2147483648)),(Z.eqb_spec y (-1));
    cbn [negb andb]; intuition congruence.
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

Theorem permitted_result : forall op x y, int_range x -> int_range y ->
  permitted_int op x y = true -> run op x y = int_result s (mathematical_int op x y).
Proof.
  intros * X Y Good. destruct op; cbn [permitted_int] in Good; try discriminate;
    cbn [mathematical_int predicate_answer].
  - exact (expression_exact N global layout E T call reverse member no_throw d s _ _ _ _ expression_add X Y
      (proj1 (signed_width _) Good)).
  - exact (expression_exact N global layout E T call reverse member no_throw d s _ _ _ _ expression_sub X Y
      (proj1 (signed_width _) Good)).
  - exact (expression_exact N global layout E T call reverse member no_throw d s _ _ _ _ expression_mul X Y
      (proj1 (signed_width _) Good)).
  - exact (quotient_exact N global layout E T call reverse member no_throw d s x y X Y (proj1 (division_guard_correct x y) Good)).
  - exact (modulo_exact N global layout E T call reverse member no_throw d s x y X Y (proj1 (division_guard_correct x y) Good)).
  - exact (left_shift N global layout E T call reverse member no_throw d s x y X (proj1 (signed_count y) Good)).
  - exact (arithmetic_shift N global layout E T call reverse member no_throw d s x y X (proj1 (signed_count y) Good)).
  - exact (signed_and N global layout E T call reverse member no_throw d s x y X Y).
  - exact (signed_or N global layout E T call reverse member no_throw d s x y X Y).
  - exact (signed_xor N global layout E T call reverse member no_throw d s x y X Y).
  - apply predicate_return; [exact X|exact Y|reflexivity].
  - apply predicate_return; [exact X|exact Y|reflexivity].
  - apply predicate_return; [exact X|exact Y|reflexivity].
  - apply predicate_return; [exact X|exact Y|reflexivity].
  - apply predicate_return; [exact X|exact Y|reflexivity].
  - apply predicate_return; [exact X|exact Y|reflexivity].
  - apply predicate_return; [exact X|exact Y|reflexivity].
  - apply predicate_return; [exact X|exact Y|reflexivity].
Qed.

Theorem rejected_result : forall op x y, op <> BSpaceship -> int_range x -> int_range y ->
  permitted_int op x y = false -> run op x y = Some Undefined.
Proof.
  intros * Integer X Y Bad. destruct op; cbn [permitted_int] in Bad; try discriminate; try contradiction.
  - apply (proj2 (expression_failure N global layout E T call reverse member no_throw d s _ _ _ _ expression_add X Y)).
    unfold int_range. rewrite <- signed_width. congruence.
  - apply (proj2 (expression_failure N global layout E T call reverse member no_throw d s _ _ _ _ expression_sub X Y)).
    unfold int_range. rewrite <- signed_width. congruence.
  - apply (proj2 (expression_failure N global layout E T call reverse member no_throw d s _ _ _ _ expression_mul X Y)).
    unfold int_range. rewrite <- signed_width. congruence.
  - apply (proj2 (quotient_undefined N global layout E T call reverse member no_throw d s x y X Y)).
    assert (~ valid_division x y) by (rewrite <- division_guard_correct; congruence).
    unfold valid_division in *. lia.
  - apply (proj2 (modulo_undefined N global layout E T call reverse member no_throw d s x y X Y)).
    assert (~ valid_division x y) by (rewrite <- division_guard_correct; congruence).
    unfold valid_division in *. lia.
  - apply (proj2 (shift_fault N global layout E T call reverse member no_throw d s true x y X Y)).
    apply Bool.andb_false_iff in Bad. rewrite Z.leb_gt,Z.ltb_ge in Bad. lia.
  - apply (proj2 (shift_fault N global layout E T call reverse member no_throw d s false x y X Y)).
    apply Bool.andb_false_iff in Bad. rewrite Z.leb_gt,Z.ltb_ge in Bad. lia.
Qed.

Theorem signed_decision : forall op x y, op <> BSpaceship -> int_range x -> int_range y ->
  run op x y = if permitted_int op x y then int_result s (mathematical_int op x y) else Some Undefined.
Proof.
  intros * Integer X Y. destruct (permitted_int op x y) eqn:Test;
    [now apply permitted_result | now apply rejected_result].
Qed.

Theorem signed_safe_iff : forall op x y, op <> BSpaceship -> int_range x -> int_range y ->
  (run op x y <> Some Undefined <-> permitted_int op x y = true).
Proof.
  intros * Integer X Y. cbn beta. rewrite (signed_decision _ _ _ Integer X Y).
  destruct (permitted_int op x y); intuition discriminate.
Qed.

Theorem signed_exact_iff : forall op x y r, op <> BSpaceship -> int_range x -> int_range y ->
  (run op x y = int_result s r <-> permitted_int op x y = true /\ r = mathematical_int op x y).
Proof.
  intros * Integer X Y. cbn beta. rewrite (signed_decision _ _ _ Integer X Y).
  destruct (permitted_int op x y); split.
  - intro H. split; [reflexivity|now injection H].
  - intros [_ ->]. reflexivity.
  - discriminate.
  - intros [H _]. discriminate.
Qed.
End Results.
