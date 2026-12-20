From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases NativeKernelObservedSlots NativeKernelShortTruth NativeKernelShortEntry NativeKernelAllBinaryEntry NativeKernelReturnCallCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma converted_integer : forall E layout k l z,
  immediate_value E layout (RInt k) (RVal (VInt l z)) (VInt k (convert k z)).
Proof. intros. split; reflexivity. Qed.

Lemma converted_init : forall E layout k l z, in_kind k z = true ->
  immediate_value E layout (RInt k) (RVal (VInit [VInt l z])) (VInt k z).
Proof.
  intros * Fits. split; [|reflexivity].
  change (of_option (if in_kind k z then Some (VInt k z) else None) = NativeCxxMachine.ret (VInt k z)).
  now rewrite Fits.
Qed.

Lemma narrowing_init : forall E layout k l z, in_kind k z = false ->
  into E layout (RInt k) (RVal (VInit [VInt l z])) = undefined.
Proof.
  intros * Narrow.
  change (of_option (if in_kind k z then Some (VInt k z) else None) = @undefined value).
  now rewrite Narrow.
Qed.

Lemma ready_integer : forall E layout k l z, in_kind k z = true ->
  immediate_value E layout (RInt k) (RVal (VInt l z)) (VInt k z).
Proof.
  intros * Fits. pose proof (converted_integer E layout k l z) as C.
  unfold convert in C. now rewrite Fits in C.
Qed.

Section Calls.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.

Theorem converted_execution : forall f p q k l ty op i z j w,
  direct_pair N f p q (RInt k) (RInt l) ty (returning p q op) ->
  k <> KLiteral -> l <> KLiteral -> flat_target ty = true ->
  forall reverse d s, int_execution N global layout E T call reverse f p q (RInt k) (RInt l)
    ty op (RVal (VInt i z)) (RVal (VInt j w)) d s =
    guard_exit (fn_noexcept f) (int_operation E layout ty op k (convert k z) l (convert l w))
      d (tick (tick s)).
Proof.
  intros * Pair K L Flat.
  eapply both_integer_orders; try eassumption; apply converted_integer.
Qed.

Theorem list_execution : forall f p q k l ty op i z j w,
  direct_pair N f p q (RInt k) (RInt l) ty (returning p q op) ->
  k <> KLiteral -> l <> KLiteral -> flat_target ty = true ->
  in_kind k z = true -> in_kind l w = true ->
  forall reverse d s, int_execution N global layout E T call reverse f p q (RInt k) (RInt l)
    ty op (RVal (VInit [VInt i z])) (RVal (VInit [VInt j w])) d s =
    guard_exit (fn_noexcept f) (int_operation E layout ty op k z l w) d (tick (tick s)).
Proof.
  intros * Pair K L Flat Z W.
  eapply both_integer_orders; try eassumption; now apply converted_init.
Qed.

Definition signed_arg name := Param (TyName "int" []) name.

Lemma signed_pair : forall member no_throw target ty op,
  resolved N (scope_of (example_function member no_throw (signed_arg "lhs") (signed_arg "rhs") target op)) target = Some ty ->
  is_reference target = false ->
  direct_pair N (example_function member no_throw (signed_arg "lhs") (signed_arg "rhs") target op)
    (signed_arg "lhs") (signed_arg "rhs") (RInt (KI 32)) (RInt (KI 32)) ty
    (returning (signed_arg "lhs") (signed_arg "rhs") op).
Proof.
  intros [] no_throw target ty op Res Val; unfold direct_pair; repeat split;
    try reflexivity; try discriminate; unfold kind_of; cbn [example_function fn_return]; now rewrite Val,Res.
Qed.

Theorem signed_call : forall member no_throw op i z j w reverse d s,
  example_call N global layout T call E reverse member no_throw (TyName "int" [])
    (RInt (KI 32)) (TyName "int" []) (RInt (KI 32)) (VInt i z) (VInt j w) op d s =
  guard_exit no_throw
    (int_operation E layout (RInt (KI 32)) op (KI 32) (convert (KI 32) z) (KI 32) (convert (KI 32) w))
    d (tick (tick s)).
Proof.
  intros. exact (converted_execution _ _ _ _ _ _ _ i z j w
    (signed_pair member no_throw (TyName "int" []) (RInt (KI 32)) op eq_refl eq_refl)
    (fun H => ltac:(discriminate)) (fun H => ltac:(discriminate)) eq_refl reverse d s).
Qed.
End Calls.
