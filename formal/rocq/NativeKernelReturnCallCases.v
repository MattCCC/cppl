From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Examples.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variable call : positive -> list rv -> exec rv.

Definition example_function (member : bool) no_throw p q target op :=
  Func "combine" "scope.cc" false (if member then "Owner" else "") member false
    no_throw [] [p;q] [None;None] target [] (Some (returning p q op)).

Definition example_call E (reverse member no_throw : bool) source a target ty x y op :=
  let p := Param source "lhs" in
  let q := Param source "rhs" in
  let f := example_function member no_throw p q target op in
  if reverse then
    reversed_entry N global layout E T call f p q a a (RVal x) (RVal y) ty (returning p q op)
  else run_function N global layout E T call f [RVal x;RVal y].

Definition int_call reverse member target ty x y op :=
  example_call plain_platform reverse member false (TyName "int" []) (RInt (KI 32)) target ty
    (VInt (KI 32) x) (VInt (KI 32) y) op.

Example wrap_return : forall reverse d,
  int_call reverse false (TyName "std::uint8_t" []) (RInt (KU 8)) 7 11 BSub d (State [] 4) =
    Some (Returned (State [] 6) (RVal (VInt (KU 8) 252))).
Proof. intros []; reflexivity. Qed.

Example bool_return : forall reverse d,
  int_call reverse true (TyName "bool" []) (RInt KBool) 7 11 BSub d (State [] 4) =
    Some (Returned (State [] 6) (RVal (VBool true))).
Proof. intros []; reflexivity. Qed.

Example overflow_before_return : forall reverse d,
  int_call reverse false (TyName "bool" []) (RInt KBool) (-2147483648) 1 BSub d (State [] 4) =
    Some Undefined.
Proof. intros []; reflexivity. Qed.

Definition text_call reverse no_throw fail :=
  example_call (example_platform fail) reverse true no_throw (TyName "std::string" []) RStr
    (TyName "std::string" []) RStr (VStr "01234567") (VStr "89abcdef") BAdd.

Example text_exit : forall reverse d,
  text_call reverse false false d (State [] 4) =
    Some (Returned (State [] 7) (RVal (VStr "0123456789abcdef"))).
Proof. intros []; reflexivity. Qed.

Example text_failure : forall reverse d,
  text_call reverse false true d (State [] 4) = Some (Raised (State [] 7) AllocationFailure).
Proof. intros []; reflexivity. Qed.

Example text_termination : forall reverse d,
  text_call reverse true true d (State [] 4) = Some Terminated.
Proof. intros []; reflexivity. Qed.
End Examples.
