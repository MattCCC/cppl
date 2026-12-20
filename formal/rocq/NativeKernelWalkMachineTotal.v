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
From CppL Require Import NativeKernelSysvClassification.
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque replay_machine run_loop table_loop replay_direct.

Theorem finish_defined : forall place t answer m r limit fuel visits exit tls,
  loop_input place t m r -> framed_replies place t answer ->
  (cursor_bound t 3 <= limit)%nat ->
  table_loop answer limit fuel m r = Some (visits,exit) ->
  exists last, finish_traversal tls exit = Some last.
Proof.
  intros * [T [N [Root L]]] Fr Bound E. destruct exit as [req|pc z|n u].
  - exists (PendingService req). reflexivity.
  - exists (CoefficientStop pc z). reflexivity.
  - destruct (loop_done_machine _ _ _ _ _ _ _ _ _ _ Fr T L N Root Bound E tls)
      as (e & Run & _).
    exists (ConstantStop e). apply finish_constant. exists n,u. exact (conj eq_refl Run).
Qed.

Theorem resume_defined : forall place t answer u limit tls,
  loop_input place t (mem u) (regs u) -> framed_replies place t answer ->
  (cursor_bound t 3 <= limit)%nat ->
  exists visits last, resume_table tls answer limit (length (rows t)) u = Some (visits,last).
Proof.
  intros * Input Fr Bound. pose proof (loop_input_words _ _ _ _ Input) as W.
  destruct Input as [T [N [Root L]]].
  destruct (table_loop_total _ _ _ _ _ _ Fr T W N Root Bound) as (xs & exit & Run).
  destruct (finish_defined _ _ _ _ _ _ _ _ _ tls (conj T (conj N (conj Root L))) Fr Bound Run)
    as (last & E).
  exists xs,last. apply resume_table_exact. exists exit. exact (conj Run E).
Qed.

Definition entry_tree s x y dst (tls : bank) (m r : bank) place t :=
  placed_arguments s x y dst /\ data_words m /\ data_words r /\ word (tls 40) /\
  m y = tree_root place t /\ linked_tree m place 0 t /\ clear_tree s place t.

Theorem subtraction_total : forall s x y dst tls m r place t answer limit,
  entry_tree s x y dst tls m r place t -> framed_replies place t answer ->
  (cursor_bound t 3 <= limit)%nat ->
  exists visits last, replay_subtraction tls answer limit (length (rows t))
    (caller_frame s x y dst m r) = Some (visits,last).
Proof.
  intros * (P & M & R & G & Root & T & Clear) Fr Bound.
  destruct (Z.eq_dec (m x) 0) as [X|X].
  - destruct (Z.eq_dec (m y) 0) as [Y|Y].
    + destruct (empty_replay _ _ _ _ _ _ _ P M R G X Y) as [e [Run _]].
      exists [],(ConstantStop e). exact (replay_direct_exit _ _ _ _ _ _ Run).
    + assert (N : t <> Leaf) by (intros ->;exact (Y Root)).
      destruct (prefix_reaches_loop _ _ _ _ _ _ _ _ _ P M R G X Root T Clear N)
        as (u & Step & Input & _).
      rewrite (replay_right_loop _ _ _ _ _ _ Step). exact (resume_defined _ _ _ _ _ _ Input Fr Bound).
  - destruct (proj2 (clone_pending_iff _ _ _ _ _ _ _ P M R G) X) as [c E].
    exists [],(AwaitClone 46 c). exact (replay_needs_clone _ _ _ _ _ _ _ E).
Qed.

Theorem replay_clock_exact : forall tls answer limit u place t fuel visits last,
  loop_input place t (mem u) (regs u) -> (cursor_bound t 3 <= limit)%nat ->
  resume_table tls answer limit fuel u = Some (visits,last) ->
  forall k, resume_table tls answer limit k u = Some (visits,last) <-> (length visits <= k)%nat.
Proof.
  intros * [T [N [Root L]]] Bound Run k. apply resume_table_exact in Run as (exit & E & F).
  split.
  - intro H. apply resume_table_exact in H as (f & Step & _).
    exact (proj1 (table_loop_clock _ _ _ _ _ _ _ _ _ T N Root Bound Step k) Step).
  - intro Le. apply resume_table_exact. exists exit. split;[|exact F].
    exact (proj2 (table_loop_clock _ _ _ _ _ _ _ _ _ T N Root Bound E k) Le).
Qed.
