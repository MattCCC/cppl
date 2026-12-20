From Stdlib Require Import Sorting.Sorted List ZArith Bool Lia Permutation.
From CppL Require Import Syntax NativeExecution NativeCxxSemantics NativeCxxMachine NativeCxxLogic NativeCxxHeapLogic LinearCanonical NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelOrderedTableStorage
  NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking
  NativeKernelPhysicalNodes NativeWideMemory NativeX86Copy NativeWideFrame NativeWideSubtract NativeX86Containers NativeX86Wide NativeX86Linear
  NativeKernelSysvFrames NativeKernelWalkLinks NativeKernelWalkFrame NativeKernelWalkRowFrame.
From CppL Require Import NativeKernelTableRegion.
From CppL Require Import NativeKernelTableLayout.
From CppL Require Import NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkDispatch NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan.
From CppL Require Import NativeKernelTableBuild NativeKernelTableLinked.
From CppL Require Import NativeKernelTableDeploy.
From CppL Require Import NativeKernelTableBind NativeKernelSysvInputs NativeKernelSysvOperands NativeKernelSysvLayout NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTableHistory NativeKernelTableRead.
From CppL Require Import NativeKernelExpressionScan.
From CppL Require Import NativeKernelTableCaller NativeKernelImageStorage NativeKernelTableExtract NativeKernelWalkMachineTotal.
From CppL Require Import NativeKernelTablePrepared NativeKernelSysvReplayEntry NativeKernelWalkInorder NativeKernelWalkMachine NativeKernelWalkSummary NativeKernelWalkOffers NativeKernelWalkGuarded.
From CppL Require Import NativeKernelTableBoot NativeKernelWalkReplies NativeKernelWalkCyclePost NativeKernelWalkLoopPost NativeKernelSysvSimulator.
From CppL Require Import NativeKernelTableStarted.
From CppL Require Import NativeKernelTableLoaded NativeKernelContainerOffsets NativeKernelTableLiveBlocks.
From CppL Require Import NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelBufferPointers NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram NativeKernelBufferRange.
From CppL Require Import NativeKernelBufferHeader NativeKernelBufferResident NativeKernelBufferAccess NativeKernelFrameBufferShared.
From CppL Require Import NativeKernelBufferMapped NativeKernelBufferLedger NativeKernelFrameBufferContext NativeKernelEncoding.
From CppL Require Import NativeKernelChecker NativeKernelBufferStacks NativeKernelBufferCeiling NativeKernelNodeSearch.
From CppL Require Import NativeKernelNodeCapacity NativeKernelBufferStackRoom NativeKernelBufferStackAccess NativeKernelBufferProjection.
From CppL Require Import NativeKernelBufferStackFrame NativeKernelTableCaptured.
From CppL Require Import NativeKernelContainerMemory.
Import ListNotations.
Local Open Scope Z_scope.

Theorem boot_room : forall E s bs p q dst M a D m pc x y t,
  valid_setup s p q dst pc x y = true -> separated p q -> read_table M a D = Some t ->
  suffix_check E (caller_reserve s bs p q) (length (cells t)) = true ->
  exists place n, boot E s bs p q dst M a D m pc x y = Started t place n.
Proof.
  intros * Site Apart Read Space.
  destruct (suffix_capacity _ _ _ Space) as [ps Pick].
  change (table_space E s (owner_region q :: owner_region p :: bs) t = Some ps) in Pick.
  exists (layout_for t ps).
  eexists. apply boot_start. split;[exact Site|]. split;[exact Apart|]. split;[exact Read|].
  unfold table_input, table_caller, bind_table. rewrite Pick. reflexivity.
Qed.

Definition ready_containers E M G H cl ca h g bs im s p q dst tls r place n t pc x y :=
  stacks_resident E M G H cl ca h g bs (revised_words im n) /\
  captured_stacks G H cl ca h g (revised_words im n) /\
  stack_access E M G H cl ca h g bs (revised_words im n) /\
  input_rep s p q dst tls n r place t pc x y /\
  Forall (captured_node linear_node_fields n) (describe_tree place 0 t).

Theorem containers_start : forall E M G H cl ca h g bs im s p q dst N a D pc x y t
  (tls r : bank) offer,
  stacks_resident E M G H cl ca h g bs im -> node_record E ->
  rows_fit D -> increasing D -> data_words r -> word (tls 40) ->
  disjoint (caller_reserve s (with_stacks im dst) p q) ->
  valid_setup s p q dst pc x y = true -> separated p q -> read_table N a D = Some t ->
  suffix_check E (caller_reserve s (with_stacks im dst) p q) (length (cells t)) = true ->
  exists place n visits last,
    boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y = Started t place n /\
    ready_containers E M G H cl ca h g bs im s p q dst tls r place n t pc x y /\
    nodes_in N None t /\ rows t = enc_terms D /\
    machine_at s p q dst tls r offer t place n = Some (visits,last) /\
    subtraction_summary (checked_services place t offer) n s p place t visits last /\
    (forall ip c, last <> AwaitClone ip c) /\
    map (read_pair_at n) (tree_order place t) = enc_terms D.
Proof.
  intros * Live A F O Reg Guard Dsp Site Apart Read Space.
  destruct (boot_room E s _ p q dst N a D (stack_words im) pc x y t Site Apart Read Space)
    as (place & n & Run).
  destruct (containers_resident E M G H cl ca h g bs im s p q dst N a D pc x y t place n tls r
    Live A F O Reg Guard Dsp Run) as (Stacks & Headers & Access & Input & Layout & Nodes & Rows).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj1 Live))))) as W.
  destruct (started_machine E s _ p q dst N a D _ pc x y t place n tls r offer
    (proj1 (node_abi_match _) A) F O W Reg Guard Run) as (visits & last & Results).
  exists place,n,visits,last. split;[exact Run|]. split.
  - exact (conj Stacks (conj Headers (conj Access (conj Input Layout)))).
  - exact (conj Nodes (conj Rows Results)).
Qed.
