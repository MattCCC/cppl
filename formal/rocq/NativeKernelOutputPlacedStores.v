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
Import ListNotations.
Local Open Scope Z_scope.

Theorem placed_stores_safe : forall E bs log id saved D ws tls answer limit entry e,
  In null_block bs -> placed_writes E bs log id saved D ws ->
  machine_path tls answer limit entry ws e -> Forall (safe_store bs) ws.
Proof.
  intros * Null (_ & _ & _ & Steps & _ & Space) Path.
  apply output_space_exact in Space as [Record _]. apply node_abi_match in Record.
  destruct Path as [[_ ->]|(u & st & m & r & _ & _ & Run & _)];[constructor|].
  apply Forall_forall. intros w Member.
  destruct (path_writes _ _ _ _ _ _ _ Run _ Member) as (before & regs & n & next & Step).
  destruct (write_issued E ws id w Member) as [key Issued].
  exact (store_bytes _ _ _ _ _ _ _ _ Record Null
    (grant_address _ _ _ _ _ _ _ Steps Issued) Step).
Qed.

(* Account for live and erased nodes before inspecting any bytes of the
   returned object. This also applies when the constant overflows. *)
Definition stores_placed E bs D ws :=
  forall log id saved, audit_events log = Some (Arena id saved) ->
    layout_check E bs saved ws = true ->
    placed_writes E bs log id saved D ws /\ Forall (safe_store bs) ws.

Theorem place_path : forall E bs D ws tls answer limit entry e,
  In null_block bs -> Forall2 wrote_row D ws ->
  machine_path tls answer limit entry ws e -> stores_placed E bs D ws.
Proof.
  intros * Null Rows Path log id saved Start Fit.
  pose proof (place_writes _ _ _ _ _ _ _ Start Rows Fit) as Placed.
  exact (conj Placed (placed_stores_safe _ _ _ _ _ _ _ _ _ _ _ _ Null Placed Path)).
Qed.
