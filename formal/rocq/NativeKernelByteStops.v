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
From CppL Require Import NativeKernelBytePause NativeKernelContainerBytes.
Import ListNotations.
Local Open Scope Z_scope.

Lemma shift_initial : forall bs m n bytes,
  (forall b, In b bs -> forall z, contains_byte b z ->
    n (containing_word z) = m (containing_word z)) ->
  keeps_bytes bs n bytes -> keeps_bytes bs m bytes.
Proof.
  intros * Word Keep b I z C. rewrite (Keep b I z C). specialize (Word b I z C).
  unfold view. unfold containing_word in Word. now rewrite Word.
Qed.

Lemma shift_stop : forall bs m n last,
  (forall b, In b bs -> forall z, contains_byte b z ->
    n (containing_word z) = m (containing_word z)) ->
  preserved_at_stop bs n last -> preserved_at_stop bs m last.
Proof.
  intros * Words Kept. destruct last;[exact Kept| | |];exact (shift_initial _ _ _ _ Words Kept).
Qed.

Local Opaque boot replay_subtraction.

Theorem loaded_all_bytes : forall s p q dst tls n r place t im keys offer visits last,
  entry_tree s p q dst tls n r place t -> n p = 0 ->
  disjoint (caller_reserve s (with_stacks im dst) p q) ->
  machine_at s p q dst tls r (screened s q keys (checked_regions (stack_blocks im) offer)) t place n =
    Some (visits,last) ->
  preserved_at_stop (stack_blocks im) n last.
Proof.
  intros * Entry X D Run.
  unfold machine_at,guarded_subtraction in Run.
  exact (every_region_exit s p q dst tls n r place t
    (checked_services place t (screened s q keys (checked_regions (stack_blocks im) offer)))
    (cursor_bound t 3) (length (rows t)) visits last (stack_blocks im)
    Entry (checked_services_framed _ _ _) (protected_safe _ _ _ _)
    (region_protection _ _ _ _ _ _ _) X (le_n _) Run
    (fun b I a C => reserved_edge _ _ _ _ _ _ _ (proj1 Entry) D I C)).
Qed.

Theorem bytes_before_and_after : forall E im s p q dst N a D pc x y t place n
  (tls r : bank) keys offer visits last,
  input_rep s p q dst tls n r place t pc x y -> node_record E ->
  rows_fit D -> increasing D ->
  disjoint (caller_reserve s (with_stacks im dst) p q) ->
  boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y = Started t place n ->
  machine_at s p q dst tls r (screened s q keys (checked_regions (stack_blocks im) offer)) t place n =
    Some (visits,last) ->
  preserved_at_stop (stack_blocks im) (stack_words im) last.
Proof.
  intros * (Entry & _ & _ & [X _] & _) A F O Dsp Start Run.
  apply (shift_stop _ _ n _).
  - intros b I z C.
    exact (boot_edge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A F O Dsp Start b (or_intror I) z C).
  - exact (loaded_all_bytes s p q dst tls n r place t im keys offer visits last Entry X Dsp Run).
Qed.
