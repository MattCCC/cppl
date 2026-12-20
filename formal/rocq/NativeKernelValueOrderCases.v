From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelValueCutCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Cases.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variable call : positive -> list rv -> exec rv.

Definition ordered_result E ty machine_ty raw1 raw2 op (reverse : bool) :=
  let p := Param ty "lhs" in
  let q := Param ty "rhs" in
  if reverse then
    reversed_body N global layout E T call free_scope p q machine_ty machine_ty
      (RVal raw1) (RVal raw2) op []
  else
    normal_body N global layout E T call free_scope p q (RVal raw1) (RVal raw2) op [].

Definition subtraction reverse a b :=
  ordered_result plain_platform (TyName "int" []) (RInt (KI 32))
    (VInt (KI 32) a) (VInt (KI 32) b) BSub reverse.

Example subtract_order : forall reverse d,
  subtraction reverse 7 11 d (State [] 4) =
    Some (Returned (State [] 6) (RVal (VInt (KI 32) (-4)))).
Proof. intros []; reflexivity. Qed.

Example subtract_overflow : forall reverse d,
  subtraction reverse (-2147483648) 1 d (State [] 4) = Some Undefined.
Proof. intros []; reflexivity. Qed.

Definition concatenation reverse fail :=
  ordered_result (example_platform fail) (TyName "std::string" []) RStr
    (VStr "01234567") (VStr "89abcdef") BAdd reverse.

Example text_order : forall reverse d,
  concatenation reverse false d (State [] 4) =
    Some (Returned (State [] 7) (RVal (VStr "0123456789abcdef"))).
Proof. intros []; reflexivity. Qed.

Example text_unwind : forall reverse d,
  concatenation reverse true d (State [] 4) =
    Some (Raised (State [] 7) AllocationFailure).
Proof. intros []; reflexivity. Qed.

Example text_noexcept : forall reverse d,
  quiet (concatenation reverse true) d (State [] 4) = Some Terminated.
Proof. intros []; reflexivity. Qed.
End Cases.

(* The raw result can name a different address when the body exposes
   the first cell. Both cells are already released in the caller. *)
Definition expose_first (p q : place) := NativeCxxMachine.ret (RVal (VPtr (Some p))).

Theorem address_left : forall x y d s,
  first_then_second x y expose_first d s =
    Some (Returned (tick (tick s)) (RVal (VPtr (Some (at_cell (next s)))))).
Proof.
  intros x y d [M n]. unfold first_then_second,expose_first,with_cell.
  cbn [NativeCxxMachine.ret next memory release tick]. rewrite Nat.eqb_refl.
  cbn [release next memory]. try rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem address_right : forall x y d s,
  second_then_first x y expose_first d s =
    Some (Returned (tick (tick s)) (RVal (VPtr (Some (at_cell (S (next s))))))).
Proof.
  intros x y d [M n]. unfold second_then_first,expose_first,with_cell.
  cbn [NativeCxxMachine.ret next memory release tick]. rewrite Nat.eqb_refl.
  cbn [release next memory]. try rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem address_order_observable : forall x y d s,
  first_then_second x y expose_first d s <> second_then_first x y expose_first d s.
Proof. intros. rewrite address_left,address_right. unfold at_cell. intros Eq. injection Eq. lia. Qed.
