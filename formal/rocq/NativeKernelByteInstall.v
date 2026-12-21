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
From CppL Require Import NativeKernelContainerMemory NativeKernelByteCoverage.
Import ListNotations.
Local Open Scope Z_scope.

(* A live byte must exclude the whole aligned word which contains it
   from the aligned stores used to initialize the caller image. *)
Lemma away_node_word : forall a p, (16 | p) -> (a < p \/ p+64 <= a) ->
  containing_word a < p \/ p+64 <= containing_word a.
Proof.
  intros * [k K] Outside.
  pose proof (containing_word_away a p 64 ltac:(exists (2*k);lia)
    ltac:(exists 8;reflexivity) Outside). lia.
Qed.

Theorem built_edge : forall E s bs t m place n b a,
  table_abi E -> NoDup (cells t) -> In b (table_reserve s bs) -> contains_byte b a ->
  build_table E s bs t m = Some (place,n) -> n (containing_word a) = m (containing_word a).
Proof.
  intros * Abi D I B Built. unfold build_table in Built.
  destruct (table_space E s bs t) as [ps|] eqn:P;[|discriminate Built]. injection Built as <- <-.
  destruct (table_allocated E s bs t ps Abi D P) as (Order & [Ext _] & _).
  unfold table_space in P. destruct (place_nodes_sound _ _ _ _ P) as [_ Placement].
  pose proof (placed_outside _ _ _ Abi Placement b I) as All.
  apply materialize_outside. rewrite plan_order, Order. apply Forall_forall.
  intros p J. pose proof (proj1 (Forall_forall _ _) All p J) as Sep.
  apply away_node_word;[exact (proj2 (proj2 (proj1 (Forall_forall _ _) Ext p J)))|].
  unfold excludes in Sep. unfold contains_byte in B. lia.
Qed.

Lemma owner_edge : forall a p, field_fits p -> ~contains_byte (owner_region p) a ->
  ~ (p <= containing_word a < p+32).
Proof.
  intros * [_ [_ [j P]]] Outside.
  unfold contains_byte,owner_region in Outside.
  cbn [NativeCxxRepresentation.base extent] in Outside.
  pose proof (containing_word_away a p 32 ltac:(exists (2*j);lia)
    ltac:(exists 4;reflexivity) ltac:(lia)). lia.
Qed.

Lemma stack_edge : forall s bs b a, room_for_frames s -> disjoint (occupied_stack s :: bs) ->
  In b bs -> contains_byte b a -> outside_frames s (containing_word a) 8.
Proof.
  intros * [_ [_ [j S]]] D I C.
  pose proof (rest_avoids _ _ _ _ D I C) as Away.
  unfold contains_byte,occupied_stack in Away.
  cbn [NativeCxxRepresentation.base extent] in Away.
  pose proof (containing_word_away a (s-64) 208 ltac:(exists (2*j-8);lia)
    ltac:(exists 26;reflexivity) ltac:(lia)). unfold outside_frames. lia.
Qed.

Theorem boot_edge : forall E s bs p q dst M a D m pc x y t place n,
  node_record E -> rows_fit D -> increasing D ->
  disjoint (caller_reserve s bs p q) ->
  boot E s bs p q dst M a D m pc x y = Started t place n ->
  forall b, In b bs -> forall z, contains_byte b z ->
    n (containing_word z) = m (containing_word z).
Proof.
  intros * Abi Fit Order Dis Start b I z C. apply boot_start in Start as (Valid & Sep & Read & Input).
  destruct (read_ready _ _ _ _ Fit Order Read) as [[Unique _] _].
  destruct (proj1 (valid_setup_exact _ _ _ _ _ _ _) Valid) as [[Stack P Q Out _ _ _] _].
  destruct (caller_avoids _ _ _ _ _ _ Dis I C) as (_ & Left & Right).
  pose proof (owner_edge _ _ P Left) as L. pose proof (owner_edge _ _ Q Right) as R.
  unfold caller_reserve,table_reserve in Dis.
  pose proof (stack_edge _ _ b z Stack (rest_live _ _ Dis)
    (or_intror (or_intror I)) C) as S.
  unfold table_input,table_caller in Input. apply bind_as_build in Input.
  assert (Member : In b (table_reserve s (owner_region q :: owner_region p :: bs)))
    by (right;right;right;right;exact I).
  rewrite (built_edge _ _ _ _ _ _ _ _ _ (proj1 (node_abi_match _) Abi) Unique Member C Input).
  unfold root_store,put. destruct (Z.eqb_spec (containing_word z) q);[exfalso;apply R;lia|].
  unfold build_input. rewrite installed_other.
  - unfold put. destruct (Z.eqb_spec (containing_word z) (frame_location s 136));[|reflexivity].
    unfold frame_location, outside_frames in *. lia.
  - intros Hit. exact (L (proj1 (operand_footprint _ _ P Hit))).
  - intros Hit. exact (R (proj1 (operand_footprint _ _ Q Hit))).
Qed.
