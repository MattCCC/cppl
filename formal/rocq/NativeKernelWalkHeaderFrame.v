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
Import ListNotations.
Local Open Scope Z_scope.


Definition header_keys h := [h+8;h+16;h+24].
Definition both_keys h g := header_keys h ++ header_keys g.

Lemma header_cells : forall h a, header_fits h -> In a (header_keys h) ->
  contains_byte (header_region h) a /\ contains_byte (header_region h) (a+7) /\ (8 | a).
Proof.
  intros * H InA. destruct (header_offsets _ H) as (_ & _ & _ & P & S & C).
  unfold contains_byte. cbn [header_region NativeCxxRepresentation.base extent].
  destruct InA as [<-|[<-|[<-|[]]]];repeat split;first [lia|assumption].
Qed.

Theorem resident_kept : forall E t M a data xs cap h p bs m n,
  resident_buffer E t M a data xs cap h p bs m -> data_words n ->
  unchanged (header_keys h) m n -> resident_buffer E t M a data xs cap h p bs n.
Proof.
  intros * (H & Head & Array & W & View) Words Keep.
  split;[exact H|]. split;[exact Head|]. split;[exact Array|]. split;[exact Words|].
  destruct (header_offsets _ Head) as (P & S & C & _).
  unfold header_image in *. rewrite P,S,C in View |- *.
  rewrite (Keep (h+8) (or_introl eq_refl)), (Keep (h+16) (or_intror (or_introl eq_refl))),
    (Keep (h+24) (or_intror (or_intror (or_introl eq_refl)))). exact View.
Qed.

Theorem stack_headers_kept : forall E M G H cl ca h g bs im n,
  stacks_resident E M G H cl ca h g bs im -> data_words n ->
  unchanged (both_keys h g) (stack_words im) n ->
  stacks_resident E M G H cl ca h g bs (revised_words im n).
Proof.
  intros * [L [R Other]] W Frame. split.
  - eapply resident_kept;[exact L|exact W|]. intros a I. apply Frame. apply in_or_app. now left.
  - split;[|exact Other]. eapply resident_kept;[exact R|exact W|].
    intros a I. apply Frame. apply in_or_app. now right.
Qed.

Theorem keys_outside : forall E M G H cl ca h g bs im s p q dst a,
  stacks_resident E M G H cl ca h g bs im ->
  disjoint (caller_reserve s (with_stacks im dst) p q) ->
  In a (both_keys h g) ->
  (8 | a) /\ (a+8 <= s-64 \/ s+144 <= a) /\ (a+8 <= dst \/ dst+64 <= a).
Proof.
  intros * Live D Member.
  destruct (stack_members _ _ _ _ _ _ _ _ _ _ Live) as (L & R & _).
  destruct Live as [[_ [HF _]] [[_ [GF _]] _]].
  assert (Key : exists b, In b (stack_blocks im) /\ contains_byte b a /\ contains_byte b (a+7) /\ (8 | a)).
  { apply in_app_or in Member as [Loc|Hyp].
    - exists (header_region h). exact (conj L (header_cells _ _ HF Loc)).
    - exists (header_region g). exact (conj R (header_cells _ _ GF Hyp)). }
  destruct Key as (b & I & Cell & Last & Align). split;[exact Align|].
  unfold caller_reserve,table_reserve,with_stacks in D. apply rest_live in D.
  pose proof (rest_avoids _ _ b a D (or_intror (or_intror (or_intror I))) Cell) as Away.
  pose proof (rest_avoids _ _ b (a+7) D (or_intror (or_intror (or_intror I))) Last) as End.
  apply rest_live,rest_live,rest_live in D.
  pose proof (rest_avoids _ _ b a D I Cell) as Result.
  pose proof (rest_avoids _ _ b (a+7) D I Last) as Limit.
  unfold contains_byte in Away,Result,End,Limit.
  cbn [occupied_stack NativeCxxRepresentation.base extent] in Away,Result,End,Limit.
  split;lia.
Qed.
