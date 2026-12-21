From Stdlib Require Import Arith List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement
  NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelIssuedGrants NativeKernelScopedRecovery.
From CppL Require Import NativeKernelOutputScope NativeKernelPeakLimit NativeKernelTracePressure NativeKernelScopedPressure.
From CppL Require Import NativeKernelOutputLifetimes NativeKernelAllocationCoverage NativeKernelOwnerStorage NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelNodePacking NativeKernelPhysicalNodes NativeKernelOutputResult NativeKernelOutputPool NativeKernelOrderedTableSteps.
From CppL Require Import NativeKernelOutputTransient.
From CppL Require Import NativeKernelPlatforms NativeKernelSubtractCases NativeKernelOutputCases NativeKernelOutputActions.
From CppL Require Import NativeKernelOrderedTable NativeKernelOutputZeros.
Import ListNotations.
Local Open Scope nat_scope.

Local Open Scope Z_scope.

Definition output_abi := with_nodes Libstdcxx16.
Definition zero_then_one := [(1%nat,0);(3%nat,1)].
Definition grant_reuse := [grant16 0;DropBlock 0 16;grant16 1].

Example zero_costs_a_grant :
  follows_rows output_abi [] zero_then_one [grant16 0] = false.
Proof. vm_compute. reflexivity. Qed.

Example zero_then_reuse :
  follows_rows output_abi [] zero_then_one grant_reuse = true /\
  row_peak 0 zero_then_one = 1%nat /\ grant_count grant_reuse = 2%nat.
Proof. vm_compute. auto. Qed.

Example transient_collision :
  follows_rows output_abi [NativeCxxRepresentation.Block 64 16] [(1%nat,0)]
    [grant16 0;DropBlock 0 16] = false.
Proof. vm_compute. reflexivity. Qed.

Example wrong_release_address :
  follows_rows output_abi [] [(1%nat,0)] [grant16 0;DropBlock 0 32] = false.
Proof. vm_compute. reflexivity. Qed.

Example wrong_release_id :
  follows_rows output_abi [] [(1%nat,0)] [grant16 0;DropBlock 1 16] = false.
Proof. vm_compute. reflexivity. Qed.

Example last_zero_raises_peak :
  row_peak 0 [(1%nat,8);(2%nat,0)] = 2%nat.
Proof. reflexivity. Qed.

(* Byte addresses. The allocator reuses the first node, then returns
   a second node at 96. The inventory order is the reverse of key order. *)
Definition two_rows parent (a : Z) :=
  if a =? 208 then 16 else
  if a =? 16 then 3 else if a =? 32 then 1 else if a =? 56 then 96 else
  if a =? 72 then 2 else if a =? 96 then 5 else if a =? 112 then 2 else
  if a =? 144 then parent else if a =? 152 then 1 else 0.

Definition example_events :=
  grant_reuse ++ [GrantBlock 2 (NativeCxxRepresentation.Block 96 64)].
Definition example_blocks := [NativeCxxRepresentation.Block 208 48].
Definition example_donor := [(1%nat,0);(3%nat,-1);(5%nat,-2)].

Example bytes_with_reuse :
  follows_rows output_abi example_blocks example_donor example_events = true /\
  read_result output_abi example_blocks [] example_events (two_rows 16) 208
    (negated_terms example_donor) =
    Some (Branch Leaf 1 (VInt (KU 32) 3) (VInt (KI 128) 1) 2
      (Branch Leaf 2 (VInt (KU 32) 5) (VInt (KI 128) 2) 1 Leaf)).
Proof. vm_compute. split; reflexivity. Qed.

Example corrupted_backlink :
  read_result output_abi example_blocks [] example_events (two_rows 96) 208
    (negated_terms example_donor) = None.
Proof. vm_compute. reflexivity. Qed.
