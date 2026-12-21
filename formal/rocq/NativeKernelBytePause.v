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
From CppL Require Import NativeKernelWalkResult NativeKernelTableLoaded.
From CppL Require Import NativeKernelOrderedTableStorage NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking.
From CppL Require Import NativeKernelPhysicalNodes NativeKernelTableRegion NativeKernelTableLayout NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan NativeKernelTableBuild NativeKernelTableLinked.
From CppL Require Import NativeKernelTableDeploy NativeKernelTableBind NativeKernelOrderedTableHistory NativeKernelTableRead.
From CppL Require Import NativeKernelExpressionScan NativeKernelTableCaller NativeKernelImageStorage NativeKernelTableExtract.
From CppL Require Import NativeKernelTablePrepared NativeKernelTableBoot NativeKernelTableStarted.
From CppL Require Import NativeKernelTableTerminals NativeKernelWalkExternal NativeKernelWalkOutside NativeKernelWalkOutput.
From CppL Require Import NativeKernelByteCoverage NativeKernelWalkFresh NativeKernelTableLiveBlocks.
From CppL Require Import NativeKernelByteGuard.
Import ListNotations.
Local Open Scope Z_scope.


Definition preserved_at_stop bs m last :=
  match last with
  | AwaitClone _ _ => False
  | PendingService req => keeps_bytes bs m (view (request_mem req))
  | CoefficientStop _ state => keeps_bytes bs m (view (mem state))
  | ConstantStop e => keeps_bytes bs m (last_bytes (as_stop e))
  end.

Lemma from_words : forall bs m n,
  (forall b, In b bs -> forall a, contains_byte b a ->
    n (containing_word a) = m (containing_word a)) ->
  keeps_bytes bs m (view n).
Proof.
  intros * Keep b I a C. specialize (Keep _ I _ C).
  unfold view. unfold containing_word in Keep. now rewrite Keep.
Qed.

Lemma early_stop : forall bs tls exit last m,
  finish_traversal tls exit = Some last ->
  (forall e, last <> ConstantStop e) ->
  keeps_bytes bs m (view (terminal_mem exit)) -> preserved_at_stop bs m last.
Proof.
  intros * Finish Early Frame. destruct last as [pc c|req|ip state|e].
  - destruct exit as [req|ip state|n r];cbn [finish_traversal] in Finish;try discriminate Finish.
    destruct (replay_direct _ _ _);discriminate Finish.
  - apply finish_waiting in Finish. subst exit. exact Frame.
  - apply finish_row_error in Finish. subst exit. exact Frame.
  - exact (False_rect _ (Early _ eq_refl)).
Qed.

Local Opaque replay_machine replay_subtraction replay_direct table_loop.

Theorem guarded_pause : forall s x y dst tls m r place t answer limit fuel visits last bs,
  entry_tree s x y dst tls m r place t -> protects (reserved_words bs) answer ->
  m x = 0 ->
  replay_subtraction tls answer limit fuel (caller_frame s x y dst m r) = Some (visits,last) ->
  (forall e, last <> ConstantStop e) ->
  (forall b, In b bs -> forall a, contains_byte b a -> outside_word s dst (containing_word a)) ->
  preserved_at_stop bs m last.
Proof.
  intros * (P & M & R & G & Root & T & Clear) Caller X Run Early Far.
  destruct (Z.eq_dec (m y) 0) as [Y|Y].
  - destruct (empty_replay _ _ _ _ _ _ _ P M R G X Y) as (exit & Fast & Facts).
    rewrite (replay_direct_exit _ _ _ _ _ _ Fast) in Run. injection Run as _ <-.
    exact (False_rect _ (Early _ eq_refl)).
  - assert (Nonempty : t <> Leaf) by (intros ->;exact (Y Root)).
    destruct (prefix_reaches_loop _ _ _ _ _ _ _ _ _ P M R G X Root T Clear Nonempty)
      as (u & Start & _).
    pose proof (proj1 (proj1 (pending_table_exact _ _ _ _) Start)) as Step.
    pose proof (proj1 (replay_dispatch_exact _ _ _ _ _ _ _ _ _) Step) as Dispatch.
    rewrite (replay_right_loop _ _ _ _ _ _ Start) in Run.
    apply resume_table_exact in Run as [exit [Loop Finish]].
    apply (early_stop _ _ _ _ _ Finish Early). apply from_words. intros b I a C.
    transitivity (mem u (containing_word a)).
    + exact (table_keeps_words _ _ _ _ _ _ _ _ Caller Loop _ (region_word _ _ _ I C)).
    + exact (dispatch_external _ _ _ _ _ _ _ _ _ P M R G X Dispatch _ (Far _ I _ C)).
Qed.

Theorem every_region_exit : forall s x y dst tls m r place t answer limit fuel visits last bs,
  entry_tree s x y dst tls m r place t -> framed_replies place t answer ->
  protects (walk_words s y) answer -> protects (reserved_words bs) answer ->
  m x = 0 -> (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s x y dst m r) = Some (visits,last) ->
  (forall b, In b bs -> forall a, contains_byte b a -> outside_word s dst (containing_word a)) ->
  preserved_at_stop bs m last.
Proof.
  intros * Entry Frame Save Region Empty Bound Run Far.
  destruct last as [pc c|req|ip state|e].
  1-3: exact (guarded_pause _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Region Empty Run
    ltac:(intros z Eq;discriminate Eq) Far).
  exact (guarded_region _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Frame Save Region
    Empty Bound Run Far).
Qed.
