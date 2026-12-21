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
From CppL Require Import NativeKernelOutputResult NativeKernelOutputZeros NativeKernelLinear NativeKernelGrantOwnership NativeKernelScopedRecovery.
From CppL Require Import NativeKernelOutputFacts NativeKernelOutputWrites NativeKernelOutputWriteLog NativeKernelOutputActions NativeKernelImageStorage.
From CppL Require Import NativeKernelOutputWriteCheck NativeKernelOutputActionCases NativeKernelOutputMachineWrites NativeKernelWalkServiceTests NativeKernelWalkFresh NativeKernelWalkOffers.
Import ListNotations.
Local Open Scope Z_scope.

Definition sample_writes m :=
  table_writes (checked_services leaf_addr leaf_table (fresh_offers (test_service 768 id (fun words => put words 768 7) true)))
    13 1 (Cpu leaf_regs m false false).

Definition kept_write := sample_writes (leaf_store 0 0).
Definition erased_write := sample_writes (put (leaf_store 0 0) 528 0).

Example instruction_addresses :
  map read_site kept_write = [512] /\ map write_site kept_write = [768] /\
  retained_sites kept_write = [768].
Proof. vm_compute. repeat split;reflexivity. Qed.

Example instruction_release :
  write_actions output_abi 4 erased_write =
    [GrantBlock 4 (NativeCxxRepresentation.Block 768 64);DropBlock 4 768] /\
  retained_sites erased_write = [].
Proof. vm_compute. repeat split;reflexivity. Qed.

Example live_collision :
  write_room output_abi [NativeCxxRepresentation.Block 800 16] erased_write = false.
Proof. vm_compute. reflexivity. Qed.

(* At 256 the little-endian root pointer is 0x300. The key is 7 and
   the two's-complement coefficient occupies all sixteen bytes. *)
Definition negative_one (a : Z) :=
  if a =? 257 then 3 else if a =? 768 then 7 else if a =? 824 then 1 else
  if (784 <=? a) && (a <? 800) then 255 else 0.

Definition example_live := [NativeCxxRepresentation.Block 256 48;
                            NativeCxxRepresentation.Block 512 64].

Example observed_result :
  read_writes output_abi example_live [] kept_write negative_one 256 [(7%nat,1)] =
    Some (Branch Leaf 1 (VInt (KU 32) 7) (VInt (KI 128) (-1)) 1 Leaf).
Proof. vm_compute. reflexivity. Qed.

Example altered_high_byte :
  read_writes output_abi example_live [] kept_write (put negative_one 799 0)
    256 [(7%nat,1)] = None.
Proof. vm_compute. reflexivity. Qed.

Example erased_result :
  read_writes output_abi example_live [] erased_write (fun _ => 0) 256 [(7%nat,0)] =
    Some Leaf.
Proof. vm_compute. reflexivity. Qed.

Example unexpected_erase :
  read_writes output_abi example_live [] erased_write negative_one 256 [(7%nat,1)] = None.
Proof. vm_compute. reflexivity. Qed.
