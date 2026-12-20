From Stdlib Require Import Sorting.Sorted List ZArith Bool Lia Permutation.
From CppL Require Import LinearCanonical NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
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
Import ListNotations.
Local Open Scope Z_scope.

Theorem layout_readback : forall place m t up,
  placed_tree m place up t ->
  Forall (captured_node linear_node_fields m) (describe_tree place up t).
Proof.
  intros * [E [_ All]]. apply Forall_forall. intros d I.
  rewrite <- (plan_order t place up) in E.
  pose proof (proj1 (Forall_forall _ _) E _ (in_map slot _ _ I)) as Here.
  exact (proj2 (node_layout_exact _ _ Here) (proj1 (Forall_forall _ _) All d I)).
Qed.

Theorem boot_preserves : forall E s bs p q dst M a D m pc x y t place n,
  node_record E -> rows_fit D -> increasing D ->
  disjoint (caller_reserve s bs p q) ->
  boot E s bs p q dst M a D m pc x y = Started t place n ->
  forall b, In b bs -> forall addr, contains_byte b addr -> n addr = m addr.
Proof.
  intros * AbiRecord Fit Order Dis Start. apply boot_start in Start as (Valid & Sep & Read & Input).
  destruct (read_ready _ _ _ _ Fit Order Read) as [[Unique _] _].
  destruct (proj1 (valid_setup_exact _ _ _ _ _ _ _) Valid) as [[Stack P Q Out _ _ _] _].
  exact (input_frame _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (node_abi_match E) AbiRecord) Unique P Q Dis Input).
Qed.

Theorem loaded_native : forall E low under im M a b N owner s p q dst m pc t place n
  (tls r : bank), node_record E -> data_words m -> data_words r -> word (tls 40) ->
  disjoint (caller_reserve s (replay_reserve im dst) p q) ->
  load_call E low under im M a b N owner s p q dst m pc = Some (Started t place n) ->
  Forall (captured_node linear_node_fields n) (describe_tree place 0 t) /\
  (forall c, In c (allocations im) -> forall addr, contains_byte c addr -> n addr = m addr) /\
  (forall addr, dst <= addr < dst+64 -> n addr = m addr).
Proof.
  intros * AbiRecord W Reg Guard D Load.
  apply loaded_call in Load as (x & Rows & y & Scan & Start).
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan)
    as [_ [(_ & Fit & Ord & _) _]].
  destruct (started_rep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tls r
    (proj1 (node_abi_match E) AbiRecord) Fit Ord W Reg Guard Start) as [[_ [Tree _]] _].
  pose proof (boot_preserves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AbiRecord Fit Ord D Start) as Keep.
  split;[exact (layout_readback _ _ _ _ Tree)|]. split.
  - intros c I. exact (Keep c (or_intror I)).
  - intros addr Range. exact (Keep (NativeCxxRepresentation.Block dst 64) (or_introl eq_refl) addr Range).
Qed.
