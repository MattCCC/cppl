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
From CppL Require Import NativeKernelOutputWriteCheck NativeKernelAllocationCoverage NativeKernelSubscriptAllocation NativeKernelOrderedTableSteps.
From CppL Require Import NativeKernelOutputCoefficients NativeKernelOutputDifference NativeKernelOutputWriteCheck NativeKernelAllocationTickets NativeKernelAllocationLog NativeKernelOutputWriteSafety.
From CppL Require Import NativeKernelOutputTransient.
From CppL Require Import NativeKernelOutputWriteLayout NativeKernelOutputWriteSpace NativeKernelOutputMachineWrites NativeKernelOutputWritePath.
From CppL Require Import NativeKernelOutputPartialRows NativeKernelOutputPartialDifference NativeKernelOutputInterruption NativeKernelOutputPlacedStores NativeKernelWalkReplies NativeKernelWalkRowExit NativeKernelWalkStep NativeKernelAllocationState NativeKernelGrantOwnership.
From CppL Require Import NativeKernelOutputPendingGrant NativeKernelWalkRowBlock NativeKernelByteCoverage NativeKernelWalkCyclePost NativeKernelWalkRowSource NativeKernelWalkFresh.
From CppL Require Import NativeKernelGrantUnwind NativeKernelWalkServiceTests NativeKernelWalkOffers NativeKernelWalkLoop NativeKernelWalkLoopStart NativeKernelOutputWriteCases NativeKernelOutputActionCases NativeKernelOutputPendingGrant NativeKernelOutputMachineWrites.
Import ListNotations.
Local Open Scope Z_scope.

Definition cut_offer dest erase :=
  fresh_offers (test_service dest id (fun words => put words dest 7) erase).

Definition cut_run input dest erase :=
  let answer := checked_services leaf_addr leaf_table (cut_offer dest erase) in
  let ws := table_writes answer 13 1 (Cpu leaf_regs input false false) in
  match table_loop answer 13 1 input leaf_regs with
  | Some (vs,AwaitTable req) =>
    Some (length vs,length ws,Some (callee req),return_offset req)
  | Some (vs,RowErrorEdge ip _) => Some (length vs,length ws,None,ip)
  | _ => None
  end.

Example cut_insert :
  cut_run (leaf_store 0 0) 512 true = Some (1%nat,0%nat,Some InsertSymbol,117).
Proof. vm_compute. reflexivity. Qed.

Example cut_remove :
  cut_run (put (leaf_store 0 0) 528 0) 768 false = Some (1%nat,0%nat,Some RemoveSymbol,163).
Proof. vm_compute. reflexivity. Qed.

Example cut_overflow :
  cut_run (put (put (leaf_store 0 0) 528 0) 536 (2^63)) 768 true =
    Some (1%nat,0%nat,None,442).
Proof. vm_compute. reflexivity. Qed.

Example pending_alias :
  site_room output_abi example_live (after_writes output_abi 0 [] kept_write) (Some 768) = false.
Proof. vm_compute. reflexivity. Qed.

Example pending_after_erase :
  site_room output_abi example_live (after_writes output_abi 0 [] erased_write) (Some 768) = true.
Proof. vm_compute. reflexivity. Qed.

Example pending_recovery :
  let actions := write_actions output_abi 0 kept_write ++ open_events output_abi 1 (Some 896) in
  let dropped := relinquish (live_writes output_abi 0 kept_write ++ open_grant output_abi 1 (Some 896)) in
  audit_events (actions ++ dropped) = Some (Arena 2 []).
Proof. vm_compute. reflexivity. Qed.
