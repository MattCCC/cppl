From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxHeapLogic NativeCxxLogic NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking NativeKernelFirstRow NativeKernelRowPacking
  NativeKernelRowStorage NativeKernelRowAssembly
  NativeKernelAssemblyShape NativeKernelPayloadSplit NativeKernelRowCopy
  NativeKernelArgumentImage NativeKernelArgumentSlices NativeKernelStackOwners
  NativeKernelInteriorImage NativeKernelInteriorLayout NativeKernelOwnerPush NativeKernelBorrowedCopy
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelRequestTrace NativeKernelRowRequests NativeKernelCopyOperation
  NativeKernelPlatforms NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelOrderedTableHistory NativeKernelSubtractCases NativeKernelLinearState
  NativeKernelTableReadCases NativeKernelMapExecCases NativeKernelMapImageCases NativeKernelMemberWrite.
Import ListNotations.

Definition table_39 := VMap None terms_key terms_value (enc_terms terms_39).
Definition original_39 := Image (firstn 4 fields_39) (allocations image_39).
Definition second_39 := Image (firstn 4 fields_39) [Block 0 64; Block 128 64].
Definition joined_39 := join_image second_39 image_39.
Definition extended_39 := (12,Cell 0 table_39)::caller_39.

Example member_without_constant : borrowed_image tag caller_39 target image_39 =
  Some (table_39,original_39).
Proof. vm_compute. reflexivity. Qed.

Example allocate_beside_live_nodes : forall lib,
  duplicate_borrow (with_nodes lib) true tag caller_39 target image_39 [] = Some second_39.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example supplied_unneeded_child : duplicate_borrow (with_nodes Libstdcxx16) true tag
  caller_39 target image_39 [Block 512 64] = None.
Proof. vm_compute. reflexivity. Qed.

Example expired_member_copy : duplicate_borrow (with_nodes Libstdcxx16) true tag
  caller_39 (field_place 7 (Some 3) F_terms) image_39 [] = None.
Proof. vm_compute. reflexivity. Qed.

Example non_map_member_copy : duplicate_borrow (with_nodes Libstdcxx16) true tag
  caller_39 (field_place 7 None F_constant) image_39 [] = None.
Proof. vm_compute. reflexivity. Qed.

Example copy_corrupt_source : duplicate_borrow (with_nodes Libstdcxx16) true tag
  caller_39 target (Image (low_bytes 4 3 :: tl fields_39) (allocations image_39)) [] = None.
Proof. vm_compute. reflexivity. Qed.

Example joined_fields : forall lib,
  read_image (with_nodes lib) true tag (owners_of extended_39 []) joined_39 = true.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example original_window_after_push :
  borrowed_image tag extended_39 target joined_39 = Some (table_39,original_39).
Proof. vm_compute. reflexivity. Qed.

Example new_window_after_push :
  borrowed_image tag extended_39 (at_cell 12) joined_39 = Some (table_39,second_39).
Proof. vm_compute. reflexivity. Qed.

Example missing_shadow_storage :
  read_image (with_nodes Libstdcxx16) true tag (owners_of extended_39 [])
    (join_image original_39 image_39) = false.
Proof. vm_compute. reflexivity. Qed.

Example restored_owner_image :
  suffix_image tag [table_39] joined_39 = image_39.
Proof. vm_compute. reflexivity. Qed.

Example released_copy : release 12 (State extended_39 13) = Some (State caller_39 13).
Proof. vm_compute. reflexivity. Qed.

Example copied_demands : copy_needs table_39 = [Row terms_key terms_value; Row terms_key terms_value].
Proof. vm_compute. reflexivity. Qed.

Example copied_capacity : forall lib,
  request_image (with_nodes lib) 11 (copy_needs table_39) (allocations second_39) = true.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example copied_indices : final_ask (with_nodes Libstdcxx16) 11 0 (copy_needs table_39) = 2.
Proof. vm_compute. reflexivity. Qed.

Example copied_operation : forall lib, obtain (with_nodes lib) (RLoc target) 1 before =
  Some (Returned (State caller_39 12) table_39).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Definition deny_at lib i :=
  allocation_policy (with_nodes lib) (fun op j _ => (Nat.eqb op 11 && Nat.eqb j i)%bool).

Example copy_first_denied : forall lib, obtain (deny_at lib 0) (RLoc target) 1 before =
  Some (Raised (State caller_39 12) AllocationFailure).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example copy_second_denied : forall lib, obtain (deny_at lib 1) (RLoc target) 1 before =
  Some (Raised (State caller_39 12) AllocationFailure).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example no_third_allocation : forall lib, obtain (deny_at lib 2) (RLoc target) 1 before =
  Some (Returned (State caller_39 12) table_39).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example empty_table_no_counter : forall lib,
  obtain (deny_at lib 0) (RLoc target) 1 (State [(7, Cell 4 (enc_expression [] 0))] 11) =
    Some (Returned (State [(7, Cell 4 (enc_expression [] 0))] 11)
      (VMap None terms_key terms_value [])).
Proof. destruct lib; vm_compute; reflexivity. Qed.
