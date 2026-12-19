(* Boundary checks exercise the executable policies and the map loop. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxHeap NativeCxxRepresentation NativeKernelPlatforms
  NativeKernelOrderedTable NativeKernelOrderedTableHistory NativeKernelOrderedTableStorage
  NativeKernelOrderedTableBorrowCases NativeKernelSubscriptAllocation NativeKernelSubtractSchedule
  NativeKernelSubtractLoop NativeKernelSubtractExits.
Import ListNotations.
Local Open Scope nat_scope.

(* Internal Node with room for its row and links, aligned to 16. *)
Definition with_nodes lib := x86_64 lib
  (fun _ => Footprint 64 4 ltac:(lia) ltac:(split; [lia|exists 4%Z; reflexivity])) reference_choices.

Definition index_node E live p :=
  serves_node (node_allocator E (RInt (KU 32)) (RInt (KI 128)) live (fun _ => p)) 0.

Example grant_between_owners : forall lib,
  index_node (with_nodes lib) [Block 128 64; Block 0 64] 64%Z = None.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example reject_overlapping_owners :
  index_node (with_nodes Libstdcxx16) [Block 0 64; Block 128 64] 48%Z = Some AllocationFailure /\
  index_node (with_nodes Libstdcxx16) [Block 0 64; Block 128 64] 80%Z = Some AllocationFailure.
Proof. vm_compute. split; reflexivity. Qed.

Example reject_short_or_misaligned :
  index_node gnu_example [] 64%Z = Some AllocationFailure /\
  index_node (with_nodes Libcxx23) [] 72%Z = Some AllocationFailure.
Proof. vm_compute. split; reflexivity. Qed.

Example last_byte_of_node :
  index_node (with_nodes Libcxx23) [] (size_max - 63)%Z = None /\
  index_node (with_nodes Libcxx23) [] (size_max - 47)%Z = Some AllocationFailure /\
  index_node (with_nodes Libcxx23) [] (-16)%Z = Some AllocationFailure.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition run_terms E x y V :=
  complete_terms E x y (free_cell 0) (checker_loop E E 0 1 0) 80 (State V 2).

Example hit_keeps_both_tables :
  match run_terms gnu_example 20 30 twin_map with
  | Some (Returned s true) =>
      lookup 0 (memory s) = Some (Cell 0 (terms (entry_tree 0 (-20)))) /\
      lookup 1 (memory s) = Some (Cell 0 (terms donor))
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Example constant_overflow_discards_terms :
  match run_terms gnu_example (- (2 ^ 127)) 1 twin_map with
  | Some (Returned s false) => memory s = [(1, Cell 0 (terms donor))]
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Definition two_maps t u := [(0, Cell 0 (terms t)); (1, Cell 0 (terms u))].

Example erase_last_coefficient :
  match run_terms gnu_example 1 1 (two_maps donor donor) with
  | Some (Returned s true) =>
      lookup 0 (memory s) = Some (Cell 1 (terms Leaf)) /\
      lookup 1 (memory s) = Some (Cell 0 (terms donor))
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Example refusal_unwinds_local_map :
  let E := node_allocator gnu_example (RInt (KU 32)) (RInt (KI 128)) [] (fun _ => 0%Z) in
  match run_terms E 1 1 (two_maps Leaf donor) with
  | Some (Raised s AllocationFailure) => memory s = [(1, Cell 0 (terms donor))]
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example coefficient_overflow_discards_terms :
  let minimum := entry_tree 0 (- (2 ^ 127)) in
  match run_terms gnu_example 0 0 (two_maps minimum donor) with
  | Some (Returned s false) => memory s = [(1, Cell 0 (terms donor))]
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.
