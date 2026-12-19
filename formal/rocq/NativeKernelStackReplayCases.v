(* Four owners with equal values. The donor occurs before the target
   in memory. All eight allocations are distinct and in neither
   argument nor address order. The target has a different AVL shape. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelPlatforms NativeKernelOrderedTable NativeKernelOrderedTableHistory
  NativeKernelSubtractCases NativeKernelLinearState NativeKernelImageStorage
  NativeKernelImageNodes NativeKernelNodePacking NativeKernelStackOwners
  NativeKernelStackOperands NativeKernelStackPlacement NativeKernelStackReplay
  NativeKernelTableReadCases.
Import ListNotations.
Local Open Scope nat_scope.

Definition first_node := Branch Leaf 5 (key32 3) (wide 30) 1 Leaf.
Definition opposite_tree := Branch first_node 6 (key32 9) (wide 90) 2 Leaf.
Definition two_tables :=
  (7,Cell 0 (VObj s_table [(s_root,owner_of opposite_tree)])) ::
  (6,Cell 0 (node (key32 9) (wide 90) first_node Leaf None 2)) ::
  (5,Cell 0 (node (key32 3) (wide 30) Leaf Leaf (Some 6) 1)) :: pair_heap.
Definition same_cell := Cell 4 (enc_expression terms_39 0).
Definition four_owners := [(9,same_cell);(7,same_cell);(5,same_cell);(3,same_cell)].
Definition borrowed_ref a := Place a (Some 4) [].
Definition caller_bytes := fields_39 ++ fields_39 ++ fields_39 ++ fields_39.
Definition blocks := [Block 0 64; Block 320 64; Block 256 64; Block 64 64;
                      Block 512 64; Block 448 64; Block 128 64; Block 384 64].
Definition full_image := Image caller_bytes blocks.

Example reverse_owner_order : forall lib,
  check_stack (with_nodes lib) true (fun _ => KI 32) full_image four_owners 10
    (borrowed_ref 5) (borrowed_ref 7) two_tables 8 7 2 =
  Some ((terms_39,0%Z),(terms_39,0%Z),(opposite_tree,pair_tree)).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example owner_position :
  donor_blocks (before_cell 7 four_owners) full_image terms_39 = [Block 256 64; Block 64 64] /\
  cell_blocks 5 four_owners full_image same_cell = [Block 512 64; Block 448 64] /\
  enclosing (before_cell 7 four_owners) full_image terms_39 =
    [Block 0 64; Block 320 64; Block 512 64; Block 448 64; Block 128 64; Block 384 64].
Proof. repeat split; reflexivity. Qed.

Example reserve_neighbors : forall lib,
  place_nodes (with_nodes lib) blocks 2 = Some [192%Z;576%Z] /\
  room_for (with_nodes lib) blocks 0 = false /\ room_for (with_nodes lib) blocks 128 = false.
Proof. destruct lib; vm_compute; repeat split; reflexivity. Qed.

Example missing_outer_bytes :
  scan_stack (with_nodes Libstdcxx16) true (fun _ => KI 32)
    (Image (fields_39 ++ fields_39) blocks) four_owners (borrowed_ref 5) (borrowed_ref 7) = None.
Proof. vm_compute. reflexivity. Qed.

Example missing_outer_reservation :
  scan_stack (with_nodes Libcxx23) true (fun _ => KI 32)
    (Image caller_bytes (skipn 1 blocks)) four_owners (borrowed_ref 5) (borrowed_ref 7) = None.
Proof. vm_compute. reflexivity. Qed.

Example alias_across_equal_cells :
  check_stack (with_nodes Libcxx23) true (fun _ => KI 32) full_image four_owners 10
    (borrowed_ref 5) (borrowed_ref 7) two_tables 8 2 2 = None.
Proof. vm_compute. reflexivity. Qed.

Example twin_subtraction :
  check_stack (with_nodes Libcxx23) true (fun _ => KI 32) full_image four_owners 10
    (borrowed_ref 7) (borrowed_ref 7) two_tables 8 2 2 =
  Some ((terms_39,0%Z),(terms_39,0%Z),(pair_tree,pair_tree)).
Proof. vm_compute. reflexivity. Qed.
