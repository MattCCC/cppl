From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases NativeKernelObservedSlots NativeKernelShortTruth NativeKernelShortEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Theorem observed_result : forall N global layout E T call f p q a b ty stmt r u x y m,
  direct_pair N f p q a b ty stmt ->
  immediate_value E layout a r x -> immediate_value E layout b u y ->
  observes_pair (placed_body p q a b
    (continue_body N global layout E T call (scope_of f) (ByValue ty) stmt)) x y m ->
  heap_blind m ->
  forall d s, run_function N global layout E T call f [r;u] d s =
    guard_exit (fn_noexcept f) m d (tick (tick s)).
Proof.
  intros * Pair R U Obs Blind d s.
  rewrite (observed_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair R U Obs Blind).
  destruct R as [R RX], U as [U UY].
  unfold reversed_entry,reversed_continuation. rewrite R,U.
  specialize (reverse_observed _ _ _ _ RX UY Obs Blind d s) as Step.
  unfold second_then_first,placed_body in Step.
  transitivity (guard_exit (fn_noexcept f) (second_then_first x y (placed_body p q a b
    (continue_body N global layout E T call (scope_of f) (ByValue ty) stmt))) d s).
  - apply guard_entry. reflexivity.
  - unfold guard_exit,quiet,second_then_first,placed_body.
    destruct (fn_noexcept f); now rewrite Step.
Qed.

Lemma logical_or_eager : forall op, eager_op op = true \/ exists stop, op = stop_op stop.
Proof. intros []; try (left; reflexivity); right; [exists false|exists true]; reflexivity. Qed.

Definition int_operation E layout ty op k z l w :=
  let x := negb (Z.eqb z 0) in let y := negb (Z.eqb w 0) in
  match op with
  | BLogAnd => cast_exit E layout ty (VBool (andb x y))
  | BLogOr => cast_exit E layout ty (VBool (orb x y))
  | _ => compute_return E layout ty op (VInt k z) (VInt l w)
  end.

Lemma int_eager : forall E layout ty op k z l w, eager_op op = true ->
  int_operation E layout ty op k z l w = compute_return E layout ty op (VInt k z) (VInt l w).
Proof. intros E layout ty []; try discriminate; reflexivity. Qed.

Lemma int_logical : forall E layout ty stop k z l w,
  let x := negb (Z.eqb z 0) in let y := negb (Z.eqb w 0) in
  int_operation E layout ty (stop_op stop) k z l w =
    cast_exit E layout ty (VBool (if stop then orb x y else andb x y)).
Proof. intros E layout ty []; reflexivity. Qed.

Theorem int_independent : forall E layout ty op k z l w, flat_target ty = true ->
  heap_blind (int_operation E layout ty op k z l w).
Proof.
  intros * Flat. destruct (logical_or_eager op) as [Eager|[stop ->]].
  - rewrite int_eager by exact Eager. now apply integer_return.
  - rewrite int_logical. now apply cast_flat.
Qed.

Section Operators.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.

Theorem int_observation : forall f p q a b ty op k z l w,
  direct_pair N f p q a b ty (returning p q op) ->
  k <> KLiteral -> l <> KLiteral ->
  observes_pair (placed_body p q a b (continue_body N global layout E T call (scope_of f)
    (ByValue ty) (returning p q op))) (VInt k z) (VInt l w) (int_operation E layout ty op k z l w).
Proof.
  intros * [_ [_ [_ [_ [_ [_ [_ [Dist [P Q]]]]]]]]] K L.
  destruct (logical_or_eager op) as [Eager|[stop ->]].
  - rewrite int_eager by exact Eager. intros px py d s X Y.
    unfold placed_body,returning. rewrite direct_locals by assumption.
    unfold load_two,chain. now rewrite X,Y.
  - rewrite int_logical. apply logical_slots; try assumption. now apply logical_integers.
Qed.

Definition int_execution (reverse : bool) f p q a b ty op r u :=
  if reverse then reversed_entry N global layout E T call f p q a b r u ty (returning p q op)
  else run_function N global layout E T call f [r;u].

Theorem both_integer_orders : forall f p q a b ty op r u k z l w,
  direct_pair N f p q a b ty (returning p q op) ->
  immediate_value E layout a r (VInt k z) -> immediate_value E layout b u (VInt l w) ->
  k <> KLiteral -> l <> KLiteral -> flat_target ty = true ->
  forall reverse d s, int_execution reverse f p q a b ty op r u d s =
    guard_exit (fn_noexcept f) (int_operation E layout ty op k z l w) d (tick (tick s)).
Proof.
  intros * Pair X Y K L Flat reverse d s.
  pose proof (int_observation _ _ _ _ _ _ _ _ z _ w Pair K L) as Obs.
  pose proof (int_independent E layout ty op k z l w Flat) as Blind.
  pose proof (observed_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair X Y Obs Blind d s) as Done.
  destruct reverse; [|exact Done]. unfold int_execution.
  rewrite <- (observed_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair X Y Obs Blind). exact Done.
Qed.
End Operators.
