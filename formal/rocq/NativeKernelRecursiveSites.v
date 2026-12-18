(* Account for direct calls to the evidence checker before changing
   their dispatch. Inspect the resolved caller and callee identities. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder
  NativeCxxSemantics NativeKernelProgram NativeKernelInterface NativeKernelLogic KernelEntry
  NativeKernelCallSites NativeKernelGuardOrder NativeCxxOperandSelection NativeKernelGuardSelection
  NativeKernelRecursiveFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition evidence_calls (fn : positive * func) :=
  filter (calling (check_function "check_under" 0)) (body_sites (snd fn)).

Definition recursive_sites :=
  flat_map evidence_calls
    (filter (fun fn => Pos.eqb (fst fn) (check_function "check_under" 0)) kernel_functions).

Definition recursive_shape (p : site) :=
  match snd p with
  | [a; b; c; d; e; f; g] =>
    match role_of a, role_of b, role_of c, role_of g with
    | Name, Name, Name, Action => true
    | _, _, _, _ => false
    end
  | _ => false
  end.

Example recursive_inventory :
  length recursive_sites = 23 /\ forallb recursive_shape recursive_sites = true /\
  length (flat_map evidence_calls (filter (fun fn => Pos.eqb (fst fn) entry_point) kernel_functions)) = 1 /\
  length (flat_map evidence_calls kernel_functions) = 24.
Proof. vm_compute. repeat split. Qed.

Theorem group_interferes : forall a b c d e f g,
  kind a = Name -> kind b = Name -> kind c = Name -> kind g = Action ->
  interfere [a; b; c; d; e; f; g] = true.
Proof.
  intros a b c d e f g A B C G. unfold interfere. cbn [concerned changing].
  rewrite A, B, C, G.
  destruct (spent a), (spent b), (spent c); try reflexivity.
  destruct (kind d), (spent d); try reflexivity;
    destruct (kind e), (spent e); try reflexivity;
    destruct (kind f), (spent f); reflexivity.
Qed.
