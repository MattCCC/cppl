From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelArgumentImage NativeKernelMemberWrite
  NativeKernelRowFrame NativeKernelRowGrant NativeKernelRowAllocation NativeKernelRowRollback
  NativeCxxMaps NativeKernelMemberMap NativeKernelMapSteps NativeCxxLogic
  NativeKernelFieldIterator NativeKernelPositionBounds NativeKernelFieldSubscript
  NativeKernelPlatforms NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelOrderedTableHistory NativeKernelSubtractCases NativeKernelLinearState
  NativeKernelTableReadCases NativeKernelRowSearch NativeKernelImageClearance.
Import ListNotations.
Local Open Scope nat_scope.

(* Exercise the actual primitive steps on the expression's terms field. *)
Definition target := field_place 7 None F_terms.
Definition cursor generation i := VIter (field_place 7 (Some generation) F_terms) i.
Definition before := State caller_39 11.
Definition after_insert := State [(7, Cell 5 (enc_expression [(3,30%Z);(6,60%Z);(9,90%Z)] 0))] 12.
Definition after_zero := State [(7, Cell 5 (enc_expression [(3,30%Z);(6,0%Z);(9,90%Z)] 0))] 12.
Definition after_erase := State [(7, Cell 5 (enc_expression [(9,90%Z)] 0))] 11.

Example find_second : map_find kernel_layout natural_order target (key32 9) 1 before =
  Some (Returned before (RVal (cursor 4 1))).
Proof. vm_compute. reflexivity. Qed.

Example absent_returns_end : map_find kernel_layout natural_order target (key32 6) 1 before =
  Some (Returned before (RVal (cursor 4 2))).
Proof. vm_compute. reflexivity. Qed.

Example erase_first : map_erase kernel_layout natural_order target (cursor 4 0) 1 before =
  Some (Returned after_erase (RVal VUnit)).
Proof. vm_compute. reflexivity. Qed.

Example erase_same_position_twice : map_erase kernel_layout natural_order target (cursor 4 0) 1 after_erase =
  Some Undefined.
Proof. vm_compute. reflexivity. Qed.

Example erase_end : map_erase kernel_layout natural_order target (cursor 4 2) 1 before =
  Some Undefined.
Proof. vm_compute. reflexivity. Qed.

Example erase_wrong_field : map_erase kernel_layout natural_order target
  (VIter (field_place 7 (Some 4) F_constant) 0) 1 before = Some Undefined.
Proof. vm_compute. reflexivity. Qed.

Example erase_by_key : map_erase kernel_layout natural_order target (key32 3) 1 before =
  Some (Returned after_erase (RVal (VSize 1))).
Proof. vm_compute. reflexivity. Qed.

Example erase_missing : map_erase kernel_layout natural_order target (key32 6) 1 before =
  Some (Returned before (RVal (VSize 0))).
Proof. vm_compute. reflexivity. Qed.

Example duplicate_skips_constructor : map_emplace (with_nodes Libstdcxx16) kernel_layout
  natural_order target (key32 9) undefined 1 before =
  Some (Returned before (RVal (VPair (cursor 4 1) (VBool false)))).
Proof. vm_compute. reflexivity. Qed.

Example missing_runs_constructor : map_emplace (with_nodes Libstdcxx16) kernel_layout
  natural_order target (key32 6) undefined 1 before = Some Undefined.
Proof. vm_compute. reflexivity. Qed.

Example emplace_between : forall lib, map_emplace (with_nodes lib) kernel_layout natural_order
  target (key32 6) (ret (wide 60)) 1 before =
  Some (Returned after_insert (RVal (VPair (cursor 5 1) (VBool true)))).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example old_successor_expired : fetch (memory after_insert) (field_mapped 7 4 F_terms 1) = None.
Proof. vm_compute. reflexivity. Qed.

Example inserted_value : fetch (memory after_insert) (field_mapped 7 5 F_terms 1) = Some (wide 60).
Proof. vm_compute. reflexivity. Qed.

Example shifted_successor : fetch (memory after_insert) (field_mapped 7 5 F_terms 2) = Some (wide 90).
Proof. vm_compute. reflexivity. Qed.

Example subscript_hit : forall lib, map_subscript (with_nodes lib) kernel_layout natural_order
  target (key32 9) 1 before = Some (Returned before (RLoc (field_mapped 7 4 F_terms 1))).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example subscript_missing : forall lib, map_subscript (with_nodes lib) kernel_layout natural_order
  target (key32 6) 1 before = Some (Returned after_zero (RLoc (field_mapped 7 5 F_terms 1))).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example default_value : fetch (memory after_zero) (field_mapped 7 5 F_terms 1) = Some (wide 0).
Proof. vm_compute. reflexivity. Qed.
