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
Import ListNotations.
Local Open Scope Z_scope.


Definition post_image im e := revised_words im (pack (last_bytes (as_stop e))).

Definition containers_after E M G H cl ca h g bs im e :=
  stacks_resident E M G H cl ca h g bs (post_image im e) /\
  captured_stacks G H cl ca h g (post_image im e) /\
  stack_access E M G H cl ca h g bs (post_image im e) /\
  unchanged (both_keys h g) (stack_words im) (stack_words (post_image im e)).

Local Opaque guarded_subtraction.

Theorem returned_containers : forall E M G H cl ca h g bs im s p q dst tls r place n t pc x y
  offer visits e,
  ready_containers E M G H cl ca h g bs im s p q dst tls r place n t pc x y ->
  disjoint (caller_reserve s (with_stacks im dst) p q) ->
  machine_at s p q dst tls r (screened s q (both_keys h g) offer) t place n =
    Some (visits,ConstantStop e) ->
  containers_after E M G H cl ca h g bs (revised_words im n) e.
Proof.
  intros * (Live & _ & _ & (Entry & _ & _ & [X _] & _) & _) D Run.
  unfold machine_at in Run.
  destruct (screened_memory s p q dst tls n r place t (both_keys h g) offer
    (cursor_bound t 3) visits e Entry X (le_n _) Run) as [W External].
  assert (Preserved : unchanged (both_keys h g) n (pack (last_bytes (as_stop e)))).
  { intros a Member. apply External;[exact Member|].
    exact (keys_outside _ _ _ _ _ _ _ _ _ _ s p q dst a Live D Member). }
  pose proof (stack_headers_kept _ _ _ _ _ _ _ _ _ _ _ Live W Preserved) as Updated.
  split;[exact Updated|]. split;[exact (read_headers _ _ _ _ _ _ _ _ _ _ Updated)|].
  exact (conj (both_stacks_safe _ _ _ _ _ _ _ _ _ _ Updated) Preserved).
Qed.

Theorem built_containers_after : forall E M G H cl ca h g bs im s p q dst N a D pc x y t place n
  (tls r : bank) offer visits e,
  stacks_resident E M G H cl ca h g bs im -> node_record E ->
  rows_fit D -> increasing D -> data_words r -> word (tls 40) ->
  disjoint (caller_reserve s (with_stacks im dst) p q) ->
  boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y = Started t place n ->
  machine_at s p q dst tls r (screened s q (both_keys h g) offer) t place n =
    Some (visits,ConstantStop e) ->
  containers_after E M G H cl ca h g bs im e.
Proof.
  intros * Live A F O R Guard Dsp Start Run.
  destruct (containers_resident E M G H cl ca h g bs im s p q dst N a D pc x y t place n tls r
    Live A F O R Guard Dsp Start) as (L & Hdr & Acc & Input & Nodes & _).
  destruct (returned_containers E M G H cl ca h g bs im s p q dst tls r place n t pc x y
    offer visits e (conj L (conj Hdr (conj Acc (conj Input Nodes)))) Dsp Run)
    as (End & Captured & Access & Preserved).
  split;[exact End|]. split;[exact Captured|]. split;[exact Access|].
  pose proof (proj1 (table_keeps_stacks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Live A F O Dsp Start)) as Keep.
  destruct (stack_members _ _ _ _ _ _ _ _ _ _ Live) as (LH & RH & _).
  destruct Live as [[_ [HF _]] [[_ [GF _]] _]].
  intros z Member. transitivity (n z);[exact (Preserved _ Member)|].
  apply in_app_or in Member as [Loc|Hyp].
  - exact (Keep _ LH z (proj1 (header_cells _ _ HF Loc))).
  - exact (Keep _ RH z (proj1 (header_cells _ _ GF Hyp))).
Qed.
