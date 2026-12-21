From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeKernelOrderedTable NativeX86Traversal NativeCxxHeap NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeCxxSyntax NativeKernelEncoding NativeKernelCertificate NativeKernelLinearState
  NativeWideSource NativeWideCorrespondence NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Registers NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation NativeWideExact.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival.
From CppL Require Import NativeKernelSysvTargets NativeKernelSysvExit NativeKernelSysvInvocation NativeKernelSysvOperands NativeKernelSysvExact.
From CppL Require Import NativeKernelSysvBytes NativeKernelSysvEffects NativeKernelSysvObservation.
From CppL Require Import NativeKernelSysvFrameProof NativeKernelSysvIsolation.
From CppL Require Import NativeKernelSysvReadout.
From CppL Require Import NativeKernelSysvLayout NativeKernelSysvEncoding NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelSysvCompleteInputs NativeKernelSysvWrap.
From CppL Require Import NativeKernelSysvDifference NativeKernelSysvPayload.
From CppL Require Import NativeKernelSysvDirect.
From CppL Require Import NativeKernelSysvReplayEntry NativeKernelSysvFront NativeKernelSysvFollow.
From CppL Require Import NativeKernelSysvSimulator.
From CppL Require Import NativeKernelSysvDispatchKinds NativeKernelSysvInvocationReplay.
From CppL Require Import NativeKernelWalkDecode NativeKernelWalkTargets NativeKernelWalkStep NativeKernelWalkFirst.
From CppL Require Import NativeKernelWalkErase NativeKernelWalkSibling NativeKernelWalkParent NativeKernelWalkClock.
From CppL Require Import NativeKernelWalkLinks NativeKernelWalkKeep NativeKernelWalkMinimum NativeKernelWalkDescent.
From CppL Require Import NativeKernelWalkClimb NativeKernelWalkChain NativeKernelWalkInorder NativeKernelWalkStop.
From CppL Require Import NativeKernelWalkSeek NativeKernelWalkRows NativeKernelWalkScan.
From CppL Require Import NativeKernelWalkDispatch NativeKernelWalkScanExact.
From CppL Require Import NativeKernelWalkFrame NativeKernelWalkDistinct.
From CppL Require Import NativeKernelWalkProjection NativeKernelWalkIndex.
From CppL Require Import NativeKernelWalkCoefficient NativeKernelWalkRowBlock NativeKernelWalkRowExit.
From CppL Require Import NativeKernelWalkRowFrame NativeKernelWalkRowKinds.
From CppL Require Import NativeKernelSysvResultMemory NativeKernelWalkFinalBlock NativeKernelWalkTerminal.
From CppL Require Import NativeKernelWalkContinue NativeKernelWalkTerminalExact NativeKernelWalkRowSource.
From CppL Require Import NativeKernelWalkReplies.
From CppL Require Import NativeKernelWalkCycle NativeKernelWalkReplyFrame.
From CppL Require Import NativeKernelWalkCyclePost.
From CppL Require Import NativeKernelWalkLoop.
From CppL Require Import NativeKernelWalkRoute.
From CppL Require Import NativeKernelWalkLoopClock NativeKernelWalkLoopPost.
From CppL Require Import NativeKernelWalkLoopBound.
From CppL Require Import NativeKernelWalkLoopStart.
From CppL Require Import NativeKernelWalkLoopFinish NativeKernelWalkReplayScan NativeKernelWalkTerminalSource.
From CppL Require Import NativeKernelWalkPrefixState.
From CppL Require Import NativeKernelWalkMachine.
From CppL Require Import NativeKernelWalkMachineTotal.
From CppL Require Import NativeKernelWalkFullReport NativeKernelSysvClassification.
From CppL Require Import NativeKernelWalkCheck NativeKernelWalkServiceGuard NativeKernelWalkOffers NativeKernelWalkSummary.
From CppL Require Import NativeKernelWalkGuarded.
From CppL Require Import NativeKernelWalkProtected NativeKernelWalkKeptWords NativeKernelWalkSaveWords.
From CppL Require Import NativeKernelWalkEpilogue NativeKernelWalkOriginal NativeKernelSysvReadout.
From CppL Require Import NativeKernelWalkResult NativeKernelTableLiveBlocks NativeKernelContainerCapacity.
From CppL Require Import NativeKernelOrderedTableStorage NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking.
From CppL Require Import NativeKernelPhysicalNodes NativeKernelTableRegion NativeKernelTableLayout NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan NativeKernelTableBuild NativeKernelTableLinked.
From CppL Require Import NativeKernelTableDeploy NativeKernelTableBind NativeKernelOrderedTableHistory NativeKernelTableRead.
From CppL Require Import NativeKernelExpressionScan NativeKernelTableCaller NativeKernelImageStorage NativeKernelTableExtract.
From CppL Require Import NativeKernelTablePrepared NativeKernelTableBoot NativeKernelTableStarted NativeKernelTableLoaded.
From CppL Require Import NativeKernelContainerOffsets NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelBufferPointers.
From CppL Require Import NativeKernelBufferIndex NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader NativeKernelBufferResident NativeKernelBufferAccess.
From CppL Require Import NativeKernelFrameBufferShared NativeKernelBufferMapped NativeKernelBufferLedger NativeKernelFrameBufferContext.
From CppL Require Import NativeKernelChecker NativeKernelBufferStacks NativeKernelBufferCeiling NativeKernelNodeSearch.
From CppL Require Import NativeKernelNodeCapacity NativeKernelBufferStackRoom NativeKernelBufferStackAccess NativeKernelBufferProjection.
From CppL Require Import NativeKernelBufferStackFrame NativeKernelTableCaptured NativeKernelContainerMemory.
From CppL Require Import NativeKernelWalkHeaderFrame NativeKernelWalkExternal NativeKernelWalkOutside NativeKernelWalkOutput NativeKernelTableTerminals.
From CppL Require Import NativeKernelContainerExit NativeKernelWalkFresh NativeKernelByteCoverage NativeKernelByteInstall NativeKernelByteGuard.
Import ListNotations.
Local Open Scope Z_scope.

Lemma destination_edge : forall dst bs b a, result_fits dst ->
  disjoint (NativeCxxRepresentation.Block dst 64 :: bs) -> In b bs ->
  contains_byte b a -> containing_word a+8 <= dst \/ dst+64 <= containing_word a.
Proof.
  intros * [[_ [_ [j Out]]] _] Dis Member C.
  pose proof (rest_avoids _ _ _ _ Dis Member C) as Away.
  unfold contains_byte in Away. cbn [NativeCxxRepresentation.base extent] in Away.
  apply containing_word_away;[exists (2*j)|exists 8|];lia.
Qed.

Lemma reserved_edge : forall s p q dst im b a, placed_arguments s p q dst ->
  disjoint (caller_reserve s (with_stacks im dst) p q) ->
  In b (stack_blocks im) -> contains_byte b a -> outside_word s dst (containing_word a).
Proof.
  intros * [Stack _ _ Output _ _ _] Dis I C. split;[exact (proj1 (containing_word_bounds a))|].
  unfold caller_reserve,table_reserve,with_stacks in Dis. apply rest_live in Dis.
  split.
  - exact (stack_edge _ _ b a Stack Dis (or_intror (or_intror (or_intror I))) C).
  - apply rest_live,rest_live,rest_live in Dis. exact (destination_edge _ _ _ _ Output Dis I C).
Qed.

Local Opaque boot replay_subtraction.

Theorem loaded_region : forall s p q dst tls n r place t im keys offer visits e,
  entry_tree s p q dst tls n r place t -> n p = 0 ->
  disjoint (caller_reserve s (with_stacks im dst) p q) ->
  machine_at s p q dst tls r (screened s q keys (checked_regions (stack_blocks im) offer)) t place n =
    Some (visits,ConstantStop e) ->
  keeps_bytes (stack_blocks im) n (last_bytes (as_stop e)).
Proof.
  intros * Entry X D Run.
  unfold machine_at,guarded_subtraction in Run.
  exact (guarded_region s p q dst tls n r place t
    (checked_services place t (screened s q keys (checked_regions (stack_blocks im) offer)))
    (cursor_bound t 3) (length (rows t))
    visits e (stack_blocks im) Entry (checked_services_framed _ _ _)
    (protected_safe _ _ _ _) (region_protection _ _ _ _ _ _ _) X (le_n _) Run
    (fun b I a C => reserved_edge _ _ _ _ _ _ _ (proj1 Entry) D I C)).
Qed.

Theorem initial_and_final_bytes : forall E M G H cl ca h g bs im s p q dst N a D pc x y t place n
  (tls r : bank) offer visits e,
  stacks_resident E M G H cl ca h g bs im -> node_record E ->
  rows_fit D -> increasing D -> data_words r -> word (tls 40) ->
  disjoint (caller_reserve s (with_stacks im dst) p q) ->
  boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y = Started t place n ->
  machine_at s p q dst tls r
    (screened s q (both_keys h g) (checked_regions (stack_blocks im) offer)) t place n =
    Some (visits,ConstantStop e) ->
  containers_after E M G H cl ca h g bs im e /\
  keeps_bytes (stack_blocks im) (stack_words im) (last_bytes (as_stop e)).
Proof.
  intros * Live A F O R Guard Dis Start Run. split.
  - exact (built_containers_after E M G H cl ca h g bs im s p q dst N a D pc x y t place n
      tls r (checked_regions (stack_blocks im) offer) visits e Live A F O R Guard Dis Start Run).
  - destruct (containers_resident E M G H cl ca h g bs im s p q dst N a D pc x y t place n tls r
      Live A F O R Guard Dis Start) as (_ & _ & _ & (Entry & _ & _ & [X _] & _) & _).
    pose proof (loaded_region s p q dst tls n r place t im (both_keys h g) offer visits e
      Entry X Dis Run) as Kept.
    intros b I z C. rewrite (Kept _ I z C).
    pose proof (boot_edge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A F O Dis Start b (or_intror I) z C) as Eq.
    unfold view. unfold containing_word in Eq. now rewrite Eq.
Qed.
