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
  NativeKernelTableReadCases NativeKernelMapExecCases NativeKernelMapImageCases NativeKernelMemberWrite
  NativeKernelBorrowCopyCases NativeKernelTextCopyCases NativeKernelConsultations
  NativeKernelCopyPolicy NativeKernelRowService NativeKernelRowSites NativeKernelRowRejection NativeKernelFailedNode.
Import ListNotations.

Definition observed_copy E s p := consultations E (next s) 0 (obtain_requests s (RLoc p)).
Definition coefficient_trace lib i := observed_copy (deny_at lib i) before target.

Example first_refusal_stops : forall lib,
  coefficient_trace lib 0 = [(0,Request 64 16)].
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example same_exit_different_trace : forall lib,
  obtain (deny_at lib 0) (RLoc target) 1 before =
    obtain (deny_at lib 1) (RLoc target) 1 before /\
  coefficient_trace lib 0 <> coefficient_trace lib 1.
Proof. destruct lib; vm_compute; split; first [reflexivity | discriminate]. Qed.

Example same_trace_different_exit : forall lib,
  coefficient_trace lib 1 = coefficient_trace lib 2 /\
  obtain (deny_at lib 1) (RLoc target) 1 before <>
    obtain (deny_at lib 2) (RLoc target) 1 before.
Proof. destruct lib; vm_compute; split; first [reflexivity | discriminate]. Qed.

Example first_candidate : forall lib, rejected_node (deny_at lib 0) 11
  terms_key terms_value 2 second_39 (0,Block 0 64).
Proof.
  intros lib. apply (proj2 (row_rejection_exact (deny_at lib 0) 11 terms_key terms_value 2
    (allocations second_39) 0 (Block 0 64) ltac:(destruct lib; vm_compute; reflexivity))).
  split; [|reflexivity]. split; [lia|]. split; [intros j H; lia|reflexivity].
Qed.

Example second_candidate : forall lib, rejected_node (deny_at lib 1) 11
  terms_key terms_value 2 second_39 (1,Block 128 64).
Proof.
  intros lib. apply (proj2 (row_rejection_exact (deny_at lib 1) 11 terms_key terms_value 2
    (allocations second_39) 1 (Block 128 64) ltac:(destruct lib; vm_compute; reflexivity))).
  split; [|reflexivity]. split; [lia|]. split; [|reflexivity].
  intros j H. assert (j = 0) by lia. now subst j.
Qed.

Example stale_generation_unobserved : forall lib,
  observed_copy (deny_at lib 0) before (field_place 7 (Some 3) F_terms) = [].
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example empty_map_unobserved : forall lib,
  observed_copy (deny_at lib 0) (State [(7, Cell 4 (enc_expression [] 0))] 11) target = [].
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example moved_map_unobserved : forall lib,
  consultations (deny_at lib 0) 11 0 (obtain_requests before (RMove target)) = [].
Proof. destruct lib; vm_compute; reflexivity. Qed.

(* The example supplies 128 bytes for the node. The request itself uses
   32 for the rounded string, 16 for the coefficient and 32 for links. *)
Example text_node_slack : forall lib,
  let node := hd (Block 0 0) (allocations (text_dst 33)) in
  (extent node - row_size (growing lib) RStr terms_value = 48)%Z.
Proof. destruct lib; vm_compute; reflexivity. Qed.

Example storage_growth_trace : observed_copy (growing Libstdcxx16)
  (State text_heap 7) (at_cell 3) = [(0,Request 80 16);(1,Request 33 1)].
Proof. vm_compute. reflexivity. Qed.

Example inline_key_trace : observed_copy (growing Libcxx23)
  (State text_heap 7) (at_cell 3) = [(0,Request 80 16)].
Proof. vm_compute. reflexivity. Qed.
