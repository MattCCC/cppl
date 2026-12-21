From Stdlib Require Import List ZArith Bool Lia Permutation Sorting.Sorted.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelNodeFields
  NativeKernelTreeRead NativeKernelOutputAddresses NativeWideSubtract NativeX86Wide
  NativeX86Linear NativeWideMemory NativeWideInputs NativeX86Copy NativeX86Result
  NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch
  NativeKernelWalkRowFrame NativeKernelTableWords NativeKernelTablePlan NativeKernelTableLinked.
From CppL Require Import NativeKernelOutputHeap NativeKernelOutputPool.
From CppL Require Import NativeKernelOutputInventory NativeKernelOutputLinks NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTableHistory NativeKernelTableRead NativeKernelTableExtract.
From CppL Require Import LinearCanonical NativeCxxLogic.
From CppL Require Import NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking NativeKernelPhysicalNodes NativeKernelSysvFrames NativeKernelWalkFrame NativeKernelTableRegion NativeKernelTableLayout NativeKernelContainerOffsets NativeKernelTableCaptured NativeKernelOutputRead NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelOutputScope NativeKernelOutputLifetimes.
From CppL Require Import NativeX86Containers.
Import ListNotations.
Local Open Scope Z_scope.

(* A node at 16 with a single coefficient. The inputs here are the
   actual word offsets, without a tree witness. *)
Definition row_image child parent height : bank :=
  fun p => if p =? 16 then 3 else if p =? 32 then 1 else
    if p =? 48 then child else if p =? 64 then parent else if p =? 72 then height else 0.

Example leaf_read :
  inspect_output [16] (row_image 0 0 1) 16 [(3%nat,1)] =
    Some (Branch Leaf 1 (VInt (KU 32) 3) (VInt (KI 128) 1) 1 Leaf).
Proof. vm_compute. reflexivity. Qed.

Example empty_read : inspect_output [] (row_image 0 0 1) 0 [] = Some Leaf.
Proof. reflexivity. Qed.

Example loop_rejected : inspect_output [16] (row_image 16 0 1) 16 [(3%nat,1)] = None.
Proof. vm_compute. reflexivity. Qed.

Example missing_child : inspect_output [16] (row_image 96 0 1) 16 [(3%nat,1)] = None.
Proof. vm_compute. reflexivity. Qed.

Example wrong_parent : inspect_output [16] (row_image 0 96 1) 16 [(3%nat,1)] = None.
Proof. vm_compute. reflexivity. Qed.

Example forged_height : inspect_output [16] (row_image 0 0 2) 16 [(3%nat,1)] = None.
Proof. vm_compute. reflexivity. Qed.

Example detached_node : inspect_output [16;96] (row_image 0 0 1) 16 [(3%nat,1)] = None.
Proof. reflexivity. Qed.

Example wrong_payload : inspect_output [16] (row_image 0 0 1) 16 [(3%nat,2)] = None.
Proof. vm_compute. reflexivity. Qed.

Definition grant16 i := GrantBlock i (NativeCxxRepresentation.Block 16 64).

Example caller_reallocated :
  output_scope [grant16 0] [DropBlock 0 16;grant16 1] = None.
Proof. vm_compute. reflexivity. Qed.

Example stale_release :
  output_scope [] [grant16 0;DropBlock 0 16;grant16 1;DropBlock 0 16] = None.
Proof. vm_compute. reflexivity. Qed.

Example honest_reuse :
  output_scope [] [grant16 0;DropBlock 0 16;grant16 1] =
  Some (initial_arena,Arena 2 [(1%nat, NativeCxxRepresentation.Block 16 64)],
    [(1%nat, NativeCxxRepresentation.Block 16 64)]).
Proof. vm_compute. reflexivity. Qed.
