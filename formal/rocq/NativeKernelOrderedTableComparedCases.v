(* Run the captured comparator on actual operands. The projection's
   domain description needs more than the inline string capacity.
   Refusing that request must unwind the local cursor. *)
From Stdlib Require Import String List ZArith Lia Permutation Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms Syntax Linear NativeCxxSemantics NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelValues NativeKernelLogic NativeKernelLinearState NativeKernelLinearValues
  NativeKernelComparison NativeKernelDescriptions NativeKernelOrderedTableTyped
  NativeKernelOrderedTablePosition NativeKernelOrderedTableEqual NativeKernelOrderedTableFind
  NativeKernelOrderedTableRank NativeKernelLinear NativeKernelOrderedTableMember
  NativeCxxProgramDepth NativeKernelDepth NativeKernelOrderedTableTraversal NativeKernelOrderedTableCompared
  NativeKernelOrderedTableTypedCases.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition projection_key := (32, false,
  Proj (TValue "a_domain_longer_than_inline_text"%string [TInt 32 false]) 0 (Var 0)).
Definition single_tree k := Branch Leaf 0 (enc_key k) (V_index 7) 1 Leaf.
Definition single_heap k query :=
  [(2, Cell 0 (enc_key query));
   (1, Cell 0 (VObj s_table [(s_root, owner_of (single_tree k))]));
   (0, Cell 0 (node (enc_key k) (V_index 7) Leaf Leaf None 1))].
Definition single_find E k query :=
  table_run E (RClass C_TypedTerm) (RInt (KU 32)) (builder_order E) tb_find
    [RLoc (at_cell 1); RLoc (at_cell 2)] 32 (State (single_heap k query) 3).

Definition result_row E k query :=
  match single_find E k query with
  | Some (Returned s r) => Some (memory s, r)
  | _ => None
  end.

Example compared_hit : result_row gnu_example stored_key stored_key =
  Some (single_heap stored_key stored_key, RVal (iterator_at (Some 0))).
Proof. vm_compute. reflexivity. Qed.

Example compared_miss : result_row gnu_example stored_key other_key =
  Some (single_heap stored_key other_key, RVal (iterator_at None)).
Proof. vm_compute. reflexivity. Qed.

Example throwing_comparison :
  match single_find (example_platform true) projection_key projection_key with
  | Some (Raised s AllocationFailure) => memory s = single_heap projection_key projection_key
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Definition projection_store :=
  [(0, Cell 2 (VObj C_Builder
     [(F_variables_, typed_rows (RInt (KU 32)) (rows (single_tree projection_key)))]))].
Definition projection_lookup refuse :=
  find_member (example_platform refuse) variable_path (enc_key projection_key)
    32 (State projection_store 1).

Example projection_found :
  result_row (example_platform false) projection_key projection_key =
    Some (single_heap projection_key projection_key, RVal (iterator_at (Some 0))) /\
  match projection_lookup false with
  | Some (Returned s r) =>
      memory s = projection_store /\ r = RVal (VIter (Place 0 (Some 2) [PField F_variables_]) 0)
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

Example throwing_member :
  match projection_lookup true with
  | Some (Raised s AllocationFailure) => memory s = projection_store
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.
