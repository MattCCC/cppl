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
Import ListNotations.
Local Open Scope Z_scope.

(* Both stack objects and all their backing storage are still live
   while the right operand is materialized in a separate region. *)
Definition with_stacks im dst :=
  NativeCxxRepresentation.Block dst 64 :: stack_blocks im.

Theorem table_keeps_stacks : forall E M G H cl ca h g bs im s p q dst N a D pc x y t place n,
  stacks_resident E M G H cl ca h g bs im -> node_record E ->
  rows_fit D -> increasing D ->
  disjoint (caller_reserve s (with_stacks im dst) p q) ->
  boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y = Started t place n ->
  keeps_blocks (stack_words im) n (stack_blocks im) /\
  (forall z, dst <= z < dst+64 -> n z = stack_words im z).
Proof.
  intros * Live A F O Dsp Run.
  pose proof (boot_preserves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A F O Dsp Run) as Keep.
  split.
  - intros b I. exact (Keep b (or_intror I)).
  - intros z B. exact (Keep (NativeCxxRepresentation.Block dst 64) (or_introl eq_refl) z B).
Qed.

Theorem containers_resident : forall E M G H cl ca h g bs im s p q dst N a D pc x y t place n
  (tls r : bank),
  stacks_resident E M G H cl ca h g bs im -> node_record E ->
  rows_fit D -> increasing D -> data_words r -> word (tls 40) ->
  disjoint (caller_reserve s (with_stacks im dst) p q) ->
  boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y = Started t place n ->
  stacks_resident E M G H cl ca h g bs (revised_words im n) /\
  captured_stacks G H cl ca h g (revised_words im n) /\
  stack_access E M G H cl ca h g bs (revised_words im n) /\
  input_rep s p q dst tls n r place t pc x y /\
  Forall (captured_node linear_node_fields n) (describe_tree place 0 t) /\
  nodes_in N None t /\ rows t = enc_terms D.
Proof.
  intros * Live A F O Reg Guard Dsp Run.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj1 Live))))) as W.
  destruct (started_rep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tls r
    (proj1 (node_abi_match _) A) F O W Reg Guard Run) as (Input & Nodes & Rows).
  pose proof (proj1 (table_keeps_stacks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Live A F O Dsp Run)) as Keep.
  pose proof (stack_memory_frame _ _ _ _ _ _ _ _ _ _ n Live
    (proj1 (proj2 (proj1 Input))) Keep) as Updated.
  split;[exact Updated|]. split;[exact (read_headers _ _ _ _ _ _ _ _ _ _ Updated)|].
  split;[exact (both_stacks_safe _ _ _ _ _ _ _ _ _ _ Updated)|].
  exact (conj Input (conj (layout_readback _ _ _ _ (proj1 (proj2 Input))) (conj Nodes Rows))).
Qed.
