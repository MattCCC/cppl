(* Include return conversion and the throwing path through the captured
   literal construction in both overflow branches. *)
From Stdlib Require Import String List ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxHeap NativeCxxSemantics NativeKernelPlatforms
  NativeKernelOrderedTable NativeKernelOrderedTableBorrowCases NativeKernelSubscriptAllocation
  NativeKernelSubtractLoop NativeKernelSubtractCases NativeKernelSubtractDiagnostic
  NativeKernelSubtractReporting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition run_report E x y V :=
  reported E E (Scope [] "" "" []) [] x y (free_cell 0) (checker_loop E E 0 1 0)
    80 (State V 2).

Definition minimum_row := entry_tree 0 (- (2 ^ 127)).
Definition donor_only := [(1, Cell 0 (terms donor))].

Example first_overflow_wins :
  match run_report gnu_example (- (2 ^ 127)) 1 (two_maps minimum_row donor) with
  | Some (Returned s (Some r)) => r = rejection Coefficient /\ memory s = donor_only
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Example constant_diagnostic_after_erase :
  match run_report llvm_example (- (2 ^ 127)) 1 (two_maps donor donor) with
  | Some (Returned s (Some r)) => r = rejection Constant /\ memory s = donor_only
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Definition no_string := allocation_policy gnu_example (fun _ _ r => Z.eqb (aligned r) 1).

Example failed_coefficient_text :
  match run_report no_string 0 0 (two_maps minimum_row donor) with
  | Some (Raised s AllocationFailure) => memory s = donor_only
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example failed_text_after_insert :
  match run_report no_string (- (2 ^ 127)) 1 (two_maps Leaf donor) with
  | Some (Raised s AllocationFailure) => memory s = donor_only
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example success_skips_text :
  match run_report no_string 1 1 (two_maps Leaf donor) with
  | Some (Returned s None) =>
      lookup 1 (memory s) = Some (Cell 0 (terms donor)) /\
      lookup 0 (memory s) = Some (Cell 1 (terms (entry_tree 0 (-50))))
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.
