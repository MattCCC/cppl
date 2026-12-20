(* A fragment containing the values member. Its keys contain one
   and two vectors. Both mapped expressions own two coefficient nodes.
   Exercise the raw slot checks without assuming a full Builder state. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelPlatforms NativeKernelOrderedTable NativeKernelOrderedTableHistory
  NativeKernelSubtractCases NativeKernelLinearState NativeKernelImageStorage
  NativeKernelImageNodes NativeKernelNodePacking NativeKernelStackOwners
  NativeKernelStackOperands NativeKernelStackPlacement NativeKernelStackReplay
  NativeKernelTableReadCases NativeKernelStackReplayCases NativeKernelObjects
  NativeKernelBorrowedWindow NativeKernelNestedDonor NativeKernelNestedCheck Syntax NativeKernelEncoding
  NativeKernelBuilderStorage NativeKernelBuilderInterior NativeKernelRowStorage
  NativeKernelRowNodeRank NativeKernelMapStorage.
Import ListNotations.
Local Open Scope nat_scope.

Definition entries :=
  map value_row [(32,true,Call 0 [Var 1],(terms_39,0%Z));
                 (32,true,Call 1 [Call 2 []],(terms_39,0%Z))].
Definition part_value := VObj C_Builder
  [(F_values_,typed_map (RClass C_Expression) entries)].
Definition layout_heap := [(7,Cell 4 part_value)].
Definition key_bytes d child :=
  [low_bytes 32 1;low_bytes 0 3;low_bytes d 3;low_bytes child 3].
Definition value_bytes := key_bytes 0 1 ++ fields_39 ++ key_bytes 1 2 ++ fields_39.
Definition layout_blocks :=
  [Block 0 1024; Block 1024 1024; Block 2048 1024; Block 3072 1024;
   Block 4096 1024; Block 5120 1024; Block 6144 1024; Block 7168 1024; Block 8192 1024].
Definition cache_layout := Image value_bytes layout_blocks.

Example map_indices : row_index 0 entries = 0 /\ row_index 1 entries = 4.
Proof. split; reflexivity. Qed.

Example only_map_nodes : row_nodes entries layout_blocks = [Block 0 1024;Block 4096 1024].
Proof. reflexivity. Qed.

Example children_in_order :
  inside_rows entries layout_blocks =
    [Block 1024 1024; Block 2048 1024; Block 3072 1024; Block 5120 1024;
     Block 6144 1024; Block 7168 1024; Block 8192 1024].
Proof. reflexivity. Qed.

Example actual_payload_positions :
  borrowed_offsets (fun _ => KI 32) layout_heap (values_path 7 0) = Some (4,2) /\
  borrowed_offsets (fun _ => KI 32) layout_heap (values_path 7 1) = Some (13,7).
Proof. split; reflexivity. Qed.

Example map_and_operands : forall lib,
  check_nested (with_nodes lib) true (fun _ => KI 32) [] cache_layout layout_heap 10
    (values_path 7 0) (values_path 7 1) two_tables 8 7 2 =
  Some (((terms_39,0%Z),(4,2)),((terms_39,0%Z),(13,7)),(opposite_tree,pair_tree)).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example bad_key_bytes : forall lib,
  read_image (with_nodes lib) true (fun _ => KI 32) [part_value]
    (Image (key_bytes 0 1 ++ fields_39 ++ key_bytes 1 3 ++ fields_39) layout_blocks) = false.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example omitted_key_allocations : forall lib,
  read_image (with_nodes lib) true (fun _ => KI 32) [part_value]
    (Image value_bytes [Block 0 1024; Block 2048 1024; Block 3072 1024;
      Block 4096 1024; Block 7168 1024; Block 8192 1024]) = false.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example payload_alias_rejected : forall lib,
  check_nested (with_nodes lib) true (fun _ => KI 32) [] cache_layout layout_heap 10
    (values_path 7 0) (values_path 7 1) pair_heap 5 2 2 = None.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example next_row_absent :
  read_nested (fun _ => KI 32) layout_heap (values_path 7 2) = None.
Proof. reflexivity. Qed.

Example nested_key_reserved :
  surrounding cache_layout (13,7) terms_39 = firstn 7 layout_blocks /\
  nested_nodes cache_layout (13,7) terms_39 = [Block 7168 1024;Block 8192 1024].
Proof. split; reflexivity. Qed.
