(* Four equal maps, two of which share an owner. The two interior
   maps must use different tree objects. A reference with no generation
   tag and a checked one to the same field must use the same tree. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelPlatforms NativeKernelOrderedTable NativeKernelOrderedTableHistory
  NativeKernelSubtractCases NativeKernelLinearState NativeKernelImageStorage
  NativeKernelImageNodes NativeKernelNodePacking NativeKernelStackOwners
  NativeKernelStackOperands NativeKernelStackPlacement NativeKernelStackReplay
  NativeKernelTableReadCases NativeKernelStackReplayCases NativeKernelObjects
  NativeKernelBorrowedWindow NativeKernelNestedDonor NativeKernelNestedCheck.
Import ListNotations.
Local Open Scope nat_scope.

Definition siblings :=
  [(9,same_cell);
   (7,Cell 4 (VPair (enc_expression terms_39 0) (enc_expression terms_39 0)));
   (3,same_cell)].
Definition lhs := Place 7 (Some 4) [PField s_second].
Definition rhs := Place 7 (Some 4) [PField s_first].
Definition same_rhs := Place 7 None [PField s_first].
Definition nested_case lib im :=
  check_nested (with_nodes lib) true (fun _ => KI 32) [] im siblings 10.

Example sibling_offsets :
  borrowed_offsets (fun _ => KI 32) siblings lhs = Some (10,4) /\
  borrowed_offsets (fun _ => KI 32) siblings rhs = Some (5,2).
Proof. split; reflexivity. Qed.

Example sibling_tables : forall lib,
  nested_case lib full_image lhs rhs two_tables 8 7 2 =
  Some (((terms_39,0%Z),(10,4)),((terms_39,0%Z),(5,2)),(opposite_tree,pair_tree)).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example alias_across_versions : forall lib,
  nested_case lib full_image same_rhs rhs pair_heap 5 2 2 =
  Some (((terms_39,0%Z),(5,2)),((terms_39,0%Z),(5,2)),(pair_tree,pair_tree)).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example truncated_table_clock : forall lib,
  nested_case lib full_image same_rhs rhs pair_heap 3 2 2 = None.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example same_contents_distinct_maps : forall lib,
  nested_case lib full_image lhs rhs pair_heap 5 2 2 = None.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example one_map_two_trees : forall lib,
  nested_case lib full_image same_rhs rhs two_tables 8 7 2 = None.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example stale_nested : forall lib,
  nested_case lib full_image (Place 7 (Some 3) [PField s_first]) rhs pair_heap 5 2 2 = None.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example wrong_member : forall lib,
  nested_case lib full_image (Place 7 (Some 4) [PIdx 0]) rhs two_tables 8 7 2 = None.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example sibling_reservations :
  nested_nodes full_image (5,2) terms_39 = [Block 256 64;Block 64 64] /\
  surrounding full_image (5,2) terms_39 =
    [Block 0 64;Block 320 64;Block 512 64;Block 448 64;Block 128 64;Block 384 64].
Proof. split; reflexivity. Qed.

Example missing_neighbor : forall lib,
  nested_case lib (Image (fields_39 ++ fields_39 ++ fields_39) blocks)
    lhs rhs two_tables 8 7 2 = None.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example sibling_overlap : forall lib,
  nested_case lib (Image caller_bytes
    [Block 0 64;Block 320 64;Block 256 64;Block 64 64;
     Block 256 64;Block 448 64;Block 128 64;Block 384 64])
    lhs rhs two_tables 8 7 2 = None.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example missing_donor_storage : forall lib,
  nested_case lib (Image caller_bytes (firstn 2 blocks ++ skipn 4 blocks))
    lhs rhs two_tables 8 7 2 = None.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example neighbor_reservation_order : forall lib,
  place_nodes (with_nodes lib) (allocations full_image) 2 = Some [192%Z;576%Z] /\
  place_nodes (with_nodes lib) (nested_nodes full_image (5,2) terms_39) 2 = Some [0%Z;128%Z].
Proof. destruct lib; vm_compute; split; reflexivity. Qed.
