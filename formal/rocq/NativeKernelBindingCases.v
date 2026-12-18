(* A reference may be repeated. A dangling reference must not become
   admissible just because some order puts the value in its place. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeCxxOperandPositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition int_slot n := (RInt (KU 32), at_cell n).
Definition zero := VInt (KU 32) 0.
Definition one_local := State [(0, Cell 0 zero)] 1.
Definition after_local := State [(0, Cell 0 zero)] 2.
Definition alias_parameters := [int_slot 0; int_slot 0].
Definition value_first := pick_position 2 left_to_right.

Example aliases_restore_positions : forall d,
  enter_in_order plain_platform kernel_layout value_first alias_parameters zero
    (fun rs => match rs with
     | [RLoc a; RLoc b; RLoc h] =>
         if Nat.eqb (root a) 0 && Nat.eqb (root b) 0 && Nat.eqb (root h) 1
         then NativeCxxMachine.ret (RVal zero) else undefined
     | _ => undefined
     end) d one_local =
  Some (Returned after_local (RVal zero)).
Proof. reflexivity. Qed.

Example unwind_aliases : forall d,
  enter_in_order plain_platform kernel_layout value_first alias_parameters zero
    (fun _ => raise AllocationFailure) d one_local =
  Some (Raised after_local AllocationFailure).
Proof. reflexivity. Qed.

Example dangling_binding : forall d,
  let ps := [int_slot 0; int_slot 1] in
  let k := fun _ : list rv => NativeCxxMachine.ret (RVal zero) in
  parameters_in_source plain_platform kernel_layout ps zero k d one_local = Some Undefined /\
  enter_in_order plain_platform kernel_layout value_first ps zero k d one_local =
    Some (Returned after_local (RVal zero)).
Proof. split; reflexivity. Qed.

Example wrong_type : forall d,
  enter_in_order plain_platform kernel_layout (pick_position 1 left_to_right)
    [(RStr, at_cell 0)] zero (fun _ => NativeCxxMachine.ret (RVal zero)) d one_local =
  Some Undefined.
Proof. reflexivity. Qed.
