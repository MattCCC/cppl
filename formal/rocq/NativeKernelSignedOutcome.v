From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases NativeKernelObservedSlots NativeKernelShortTruth NativeKernelShortEntry NativeKernelAllBinaryEntry NativeKernelReturnCallCases NativeKernelConvertedCall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition via_arith op :=
  match op with BLogAnd | BLogOr | BEq | BNe | BSpaceship => false | _ => true end.

Theorem guarded_arith : forall E layout ty op k z l w, via_arith op = true ->
  forall flag d s, guard_exit flag (int_operation E layout (RInt ty) op k z l w) d s =
    match arith op k z l w with
    | Some (_,r) => Some (Returned s (RVal (VInt ty (convert ty r))))
    | None => Some Undefined
    end.
Proof.
  intros * Route flag d s.
  assert (Go : int_operation E layout (RInt ty) op k z l w =
    chain (integer (arith op k z l w)) (cast_exit E layout (RInt ty)))
    by (destruct op; try discriminate; reflexivity).
  rewrite Go. destruct (arith op k z l w) as [[m r]|]; destruct flag; reflexivity.
Qed.

Lemma signed_width : forall z, in_kind (KI 32) z = true <-> (-2147483648 <= z < 2147483648)%Z.
Proof.
  intros. cbn [in_kind]. rewrite Bool.andb_true_iff, Z.leb_le,Z.ltb_lt. reflexivity.
Qed.

Lemma signed_ready : forall z, (-2147483648 <= z < 2147483648)%Z -> convert (KI 32) z = z.
Proof. intros * Range. unfold convert. now rewrite (proj2 (signed_width z) Range). Qed.

Definition int_range z := (-2147483648 <= z < 2147483648)%Z.
Definition int_result s z := Some (Returned (tick (tick s)) (RVal (VInt (KI 32) z))).
Definition int_arith op z w := arith op (KI 32) z (KI 32) w.

Section Calls.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.

Definition signed_execution reverse member no_throw op z w :=
  example_call N global layout T call E reverse member no_throw (TyName "int" [])
    (RInt (KI 32)) (TyName "int" []) (RInt (KI 32)) (VInt (KI 32) z) (VInt (KI 32) w) op.

Theorem signed_outcome : forall op z w, via_arith op = true -> int_range z -> int_range w ->
  forall reverse member no_throw d s, signed_execution reverse member no_throw op z w d s =
    match int_arith op z w with
    | Some (_,r) => int_result s (convert (KI 32) r)
    | None => Some Undefined
    end.
Proof.
  intros * Route Z W reverse member no_throw d s. unfold signed_execution.
  rewrite signed_call,(signed_ready z Z),(signed_ready w W).
  apply guarded_arith. exact Route.
Qed.

Theorem signed_undefined : forall op z w, via_arith op = true -> int_range z -> int_range w ->
  forall reverse member no_throw d s,
    signed_execution reverse member no_throw op z w d s = Some Undefined <-> int_arith op z w = None.
Proof.
  intros * Route Z W reverse member no_throw d s. rewrite signed_outcome by assumption.
  destruct (int_arith op z w) as [[k x]|]; split; intros; try discriminate; reflexivity.
Qed.

Theorem signed_defined : forall op z w, via_arith op = true -> int_range z -> int_range w ->
  forall reverse member no_throw d s,
    (exists r, signed_execution reverse member no_throw op z w d s = int_result s r) <->
    exists k x, int_arith op z w = Some (k,x).
Proof.
  intros * Route Z W reverse member no_throw d s.
  setoid_rewrite (signed_outcome op z w Route Z W).
  destruct (int_arith op z w) as [[k x]|].
  - split; intros; repeat eexists.
  - split; [intros [r H]|intros [k [x H]]]; discriminate.
Qed.

Theorem signed_exact : forall op z w r, via_arith op = true -> int_range z -> int_range w ->
  int_range r -> int_arith op z w = Some (KI 32,r) ->
  forall reverse member no_throw d s, signed_execution reverse member no_throw op z w d s = int_result s r.
Proof.
  intros * Route Z W R Result reverse member no_throw d s.
  rewrite signed_outcome by assumption. rewrite Result. now rewrite signed_ready.
Qed.
End Calls.
