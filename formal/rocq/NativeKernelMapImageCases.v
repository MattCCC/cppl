From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelArgumentImage NativeKernelMemberWrite
  NativeKernelRowFrame NativeKernelRowGrant NativeKernelRowAllocation NativeKernelRowRollback
  NativeCxxMaps NativeKernelMemberMap NativeKernelMapSteps NativeCxxLogic
  NativeKernelFieldIterator NativeKernelPositionBounds NativeKernelFieldSubscript
  NativeKernelPlatforms NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelOrderedTableHistory NativeKernelSubtractCases NativeKernelLinearState
  NativeKernelTableReadCases NativeKernelRowSearch NativeKernelImageClearance NativeKernelMapExecCases NativeKernelFirstRow.
Import ListNotations.
Local Open Scope nat_scope.

Definition tag (_ : sym) := KI 32.
Definition payload_6 := Image [low_bytes 6 3; low_bytes 60 15] [].
Definition terms_key := RInt (KU 32).
Definition terms_value := RInt (KI 128).
Definition allocate_6 E payload :=
  row_grant E true tag terms_key terms_value (key32 6) (wide 60) payload (allocations image_39).
Definition terms_insert E p :=
  row_insert tag [] None terms_key terms_value (enc_terms terms_39) 1
    (reserved_payload E p payload_6) image_39.
Definition terms_erase :=
  row_remove tag [] None terms_key terms_value (enc_terms terms_39) 0 (key32 3,wide 30) image_39.

Example zero_address_free : forall lib, allocate_6 (with_nodes lib) payload_6 = Some 0%Z.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example short_node : allocate_6 gnu_example payload_6 = None.
Proof. vm_compute. reflexivity. Qed.

Example corrupt_key : allocate_6 (with_nodes Libstdcxx16)
  (Image [low_bytes 7 3; low_bytes 60 15] []) = None.
Proof. vm_compute. reflexivity. Qed.

Example truncated_value : allocate_6 (with_nodes Libstdcxx16)
  (Image [low_bytes 6 3; low_bytes 60 14] []) = None.
Proof. vm_compute. reflexivity. Qed.

Example extra_block : allocate_6 (with_nodes Libstdcxx16)
  (Image (integers payload_6) [Block 512 64]) = None.
Proof. vm_compute. reflexivity. Qed.

Example blocked_start : forall lib, row_available (with_nodes lib) terms_key terms_value
  (allocations image_39) 64 = false.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example unaligned_gap : forall lib, row_available (with_nodes lib) terms_key terms_value
  (allocations image_39) 129 = false.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example past_live_blocks : forall lib, seek_row (with_nodes lib) terms_key terms_value
  [Block 0 64; Block 64 64; Block 128 64] = Some 192%Z.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example middle_address_reused : forall lib,
  let live := [Block 128 64; Block 0 64] in
  seek_row (with_nodes lib) terms_key terms_value live = Some 192%Z /\
  first_row (with_nodes lib) terms_key terms_value live = Some 64%Z /\
  first_row (with_nodes lib) terms_key terms_value (rev live) = Some 64%Z.
Proof. destruct lib; vm_compute; repeat split; reflexivity. Qed.

Example stored_blocks_order : forall lib, allocations (terms_insert (with_nodes lib) 0) =
  [Block 256 64; Block 0 64; Block 64 64].
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example committed_bytes : forall lib, read_image (with_nodes lib) true tag
  (owners_of (memory after_insert) []) (terms_insert (with_nodes lib) 0) = true.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example committed_collision : forall lib, read_image (with_nodes lib) true tag
  (owners_of (memory after_insert) []) (terms_insert (with_nodes lib) 64) = false.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example stale_image : forall lib, read_image (with_nodes lib) true tag
  (owners_of (memory after_insert) []) image_39 = false.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example erase_retains_constant : integers terms_erase =
  [low_bytes 9 3; low_bytes 90 15; low_bytes 0 15].
Proof. vm_compute. reflexivity. Qed.

Example erase_retains_other_node : allocations terms_erase = [Block 64 64].
Proof. vm_compute. reflexivity. Qed.

Example erased_image_matches : forall lib, read_image (with_nodes lib) true tag
  (owners_of (memory after_erase) []) terms_erase = true.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example insert_erase_identity : forall lib,
  row_remove tag [] None terms_key terms_value (enc_terms [(3,30%Z);(6,60%Z);(9,90%Z)])
    1 (key32 6,wide 60) (terms_insert (with_nodes lib) 0) = image_39.
Proof. destruct lib; vm_compute; reflexivity. Qed.
