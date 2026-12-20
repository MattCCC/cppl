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
Import ListNotations.
Local Open Scope Z_scope.

Theorem dispatch_words : forall s x y dst tls m r u pc,
  placed_arguments s x y dst -> m x = 0 ->
  dispatch_from s x y dst tls m r u pc -> data_words (mem u).
Proof.
  intros * P X (t & w & Start & Step).
  destruct (trace_initial _ _ _ _ _ _ _ _ _ P X Start) as [_ (_ & S & Q & _)].
  destruct P as [Room Left Right Target AX AY AD].
  assert (Fit : field_fits (t 4)) by (rewrite S;now apply frames_hold_constant).
  assert (Rhs : field_fits (t 14)) by now rewrite Q.
  assert (Apart : separated (t 4) (t 14)) by (rewrite S,Q;now apply frames_away_from_rhs).
  destruct (bytes_dispatch t (pack (view w)) false false Fit Rhs Apart)
    as (v & Run & Copy & _).
  rewrite Step in Run. injection Run as <- _. rewrite Copy. apply copied_words,pack_words,viewed_bytes.
Qed.

Theorem dispatch_layout : forall s x y dst tls m r u pc,
  placed_arguments s x y dst -> m x = 0 ->
  dispatch_from s x y dst tls m r u pc -> ready_at s x y dst r (regs u) ->
  prefix_layout (mem u) (regs u).
Proof.
  intros * P X Run [D [SP _]]. pose proof (dispatch_words _ _ _ _ _ _ _ _ _ P X Run) as W.
  destruct P as [Room Left Right Target AX AY AD].
  unfold prefix_layout,last_layout. cbn [regs mem].
  change (seeded_regs (regs u) 3) with (regs u 3).
  change (seeded_regs (regs u) 4) with (regs u 4).
  rewrite D,SP.
  exact (conj W (conj (frames_hold_constant _ Room) (conj Target (room_for_result _ _ Room AD)))).
Qed.

Definition loop_input place t m (r : bank) :=
  linked_tree m place 0 t /\ t <> Leaf /\ r 2 = tree_root place t /\ prefix_layout m r.

Theorem prefix_reaches_loop : forall s x y dst tls m r place t,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = tree_root place t -> linked_tree m place 0 t ->
  clear_tree s place t -> t <> Leaf ->
  exists u, replay_machine tls (caller_frame s x y dst m r) = Some (TablePending 89 u) /\
    loop_input place t (mem u) (regs u) /\ node_frame m (mem u) place t /\
    ready_at s x y dst r (regs u).
Proof.
  intros * P M R G X Root T A N.
  destruct (dispatch_loop_tree _ _ _ _ _ _ _ _ _ P M R G X Root T A N)
    as (u & Run & Y & Links & Frame & Ready).
  pose proof (proj1 (proj1 (pending_table_exact _ _ _ _) Run)) as Step.
  pose proof (proj1 (replay_dispatch_exact _ _ _ _ _ _ _ _ _) Step) as D.
  pose proof (dispatch_layout _ _ _ _ _ _ _ _ _ P X D Ready) as L.
  exists u. exact (conj Run (conj (conj Links (conj N (conj Y L))) (conj Frame Ready))).
Qed.

Theorem loop_input_words : forall place t m r, loop_input place t m r -> data_words m.
Proof. intros * [_ [_ [_ L]]]. exact (proj1 L). Qed.
