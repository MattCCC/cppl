From Stdlib Require Import String List Bool Arith ZArith Lia Permutation.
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
  NativeKernelTableReadCases NativeKernelMapExecCases NativeKernelMapImageCases NativeKernelMemberWrite NativeKernelBorrowCopyCases.
Import ListNotations.


(* Both platforms store the same key. The 16-byte string needs an
   allocation only with the shorter inline buffer. Double its capacity. *)
Definition larger_node (t : rty) :=
  match t with
  | RPair _ _ => Footprint 48 4 ltac:(lia) ltac:(split; [lia|exists 3%Z; reflexivity])
  | _ => Footprint 128 4 ltac:(lia) ltac:(split; [lia|exists 8%Z; reflexivity])
  end.

Definition growing lib := x86_64 lib larger_node
  (Choices (fun _ => 0) (fun _ n => (2 * n)%Z) (fun _ => false)
    (fun _ i _ => Nat.eqb i 1) (fun _ => 0)).

Definition text_entries := [(VStr "0123456789abcdef"%string,wide 60)].
Definition text_value := VMap None RStr terms_value text_entries.
Definition text_src := Image [low_bytes 60 15] [Block 512 128;Block 768 33].
Definition text_copy lib n := build_copy (growing lib) true tag None RStr terms_value
  text_entries text_src [Block 256 n] (allocations text_src).
Definition text_dst n := Image (integers text_src) [Block 0 128;Block 256 n].
Definition text_heap := [(3,Cell 0 text_value)].
Definition text_get lib := obtain (growing lib) (RLoc (at_cell 3)) 1 (State text_heap 7).

Example text_source_read : forall lib,
  read_image (growing lib) true tag [text_value] text_src = true.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example string_request_order :
  copy_needs text_value = [Row RStr terms_value; Text 16].
Proof. vm_compute. reflexivity. Qed.

Example string_grown : demand_of (growing Libstdcxx16) 7 (Text 16) = Ask (Request 33 1).
Proof. vm_compute. reflexivity. Qed.

Example string_stays_inline : demand_of (growing Libcxx23) 7 (Text 16) = Enough.
Proof. vm_compute. reflexivity. Qed.

Example minimal_storage_fits : forall lib, text_copy lib 17 = Some (text_dst 17).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example growth_needs_more :
  request_image (growing Libstdcxx16) 7 (copy_needs text_value) (allocations (text_dst 17)) = false.
Proof. vm_compute. reflexivity. Qed.

Example no_growth_inline :
  request_image (growing Libcxx23) 7 (copy_needs text_value) (allocations (text_dst 17)) = true.
Proof. vm_compute. reflexivity. Qed.

Example growth_exact_capacity : forall lib,
  request_image (growing lib) 7 (copy_needs text_value) (allocations (text_dst 33)) = true.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example missing_terminator : text_copy Libstdcxx16 16 = None.
Proof. vm_compute. reflexivity. Qed.

Example inline_zero_extent : text_copy Libcxx23 0 = Some (text_dst 0).
Proof. vm_compute. reflexivity. Qed.

Example child_overlaps_source : forall lib,
  build_copy (growing lib) true tag None RStr terms_value text_entries text_src
    [Block 520 33] (allocations text_src) = None.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example child_forces_alignment : forall lib,
  build_copy (growing lib) true tag None RStr terms_value text_entries text_src
    [Block 0 33] (allocations text_src) =
  Some (Image (integers text_src) [Block 48 128;Block 0 33]).
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example string_live_budget : final_ask (growing Libstdcxx16) 7 0 (copy_needs text_value) = 2.
Proof. vm_compute. reflexivity. Qed.

Example inline_live_budget : final_ask (growing Libcxx23) 7 0 (copy_needs text_value) = 1.
Proof. vm_compute. reflexivity. Qed.

Example string_denied_second : text_get Libstdcxx16 = Some (Raised (State text_heap 8) AllocationFailure).
Proof. vm_compute. reflexivity. Qed.

Example inline_skips_denied : text_get Libcxx23 = Some (Returned (State text_heap 8) text_value).
Proof. vm_compute. reflexivity. Qed.
