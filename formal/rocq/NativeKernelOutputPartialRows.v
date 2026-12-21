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
From CppL Require Import NativeKernelWalkMachine NativeKernelWalkOffers NativeKernelWalkGuarded NativeKernelTableStarted.
From CppL Require Import NativeKernelOutputWrites.
From CppL Require Import NativeKernelOutputWritePath.
From CppL Require Import NativeKernelWalkFresh NativeKernelWalkFrame NativeKernelWalkCyclePost NativeKernelTableLinked NativeKernelLinearState NativeKernelOutputZeros NativeKernelWalkDispatch NativeKernelWalkRowSource NativeKernelOutputMachineWrites.
From CppL Require Import NativeKernelWalkFreshStep NativeKernelOutputCoefficients.
From CppL Require Import NativeKernelOutputInterruption.
Import ListNotations.
Local Open Scope Z_scope.

Definition earlier_write answer (initial : bank) w :=
  exists m r n next, completed_write answer m r w n next /\
    read_pair_at m (read_site w) = read_pair_at initial (read_site w).

Definition partial_rows answer initial (visits : list Z) stop ws :=
  Forall (earlier_write answer initial) ws /\
  exists (m r : bank), visits = map read_site ws ++ [r 15] /\
    read_pair_at m (r 15) = read_pair_at initial (r 15) /\
    halted_at answer m r stop.

Lemma preserved_head : forall place t initial m p ps, linked_tree initial place 0 t ->
  node_frame initial m place t -> incl (p::ps) (tree_order place t) ->
  read_pair_at m p = read_pair_at initial p.
Proof.
  intros * Tree Keep Sub.
  pose proof (preserved_pairs _ _ _ _ _ Tree Keep Sub) as Pairs.
  exact (f_equal (hd (read_pair_at m p)) Pairs).
Qed.

Local Opaque run_cycle next_cursor record_write.

Theorem partial_loop : forall place t answer limit initial fuel m st visits stop,
  linked_tree initial place 0 t -> framed_replies place t answer -> inserts_zero answer ->
  node_frame initial m place t -> at_boundary st = true ->
  incl visits (tree_order place t) ->
  run_loop answer limit fuel m st = Some (visits,interrupted_loop stop) ->
  partial_rows answer initial visits stop (collect_writes answer limit fuel m st).
Proof.
  intros place t answer limit initial fuel. induction fuel as [|k IH];
    intros m [pc r zf|sym ip r] visits stop Tree Frame Fresh Keep B Sub Run;
    try discriminate B;apply boundary_pc in B as [->| ->].
  - discriminate Run.
  - rewrite loop_constant in Run. destruct stop;discriminate.
  - cbn [run_loop] in Run. cbn [collect_writes].
    pose proof (links_frame _ _ _ _ _ Tree Keep) as Current.
    destruct (run_cycle answer m r) as [[req|ip v|n next]|] eqn:C;[| | |discriminate].
    + destruct stop as [waiting|];[|discriminate]. injection Run as <- <-.
      split;[constructor|]. exists m,r. split;[reflexivity|]. split.
      * exact (preserved_head _ _ _ _ _ _ Tree Keep Sub).
      * exact (pending_detail _ _ _ _ Fresh C).
    + destruct stop as [|at_pc u];[discriminate|]. injection Run as <- <- <-.
      split;[constructor|]. exists m,r. split;[reflexivity|]. split.
      * exact (preserved_head _ _ _ _ _ _ Tree Keep Sub).
      * exact (overflow_detail _ _ _ _ _ _ _ Frame Fresh Current C).
    + destruct (next_cursor n limit next) as [u|] eqn:Next;[|discriminate].
      destruct (run_loop answer limit k n u) as [[ys exit]|] eqn:Step;[|discriminate].
      injection Run as <- ->.
      destruct (cycle_write _ _ _ _ _ _ _ Frame C) as (w & Record & Done).
      rewrite Record.
      destruct (cycle_exact _ _ _ _ _ _ Frame Current C) as [_ [_ Saved]].
      assert (Tail : incl ys (tree_order place t)) by (intros p I;apply Sub;now right).
      destruct (IH _ _ _ _ Tree Frame Fresh (node_frame_trans _ _ _ _ _ Keep Saved)
        (cursor_boundary _ _ _ _ Next) Tail Step) as (Rows & last & ret & Eq & Pair & Halt).
      split.
      * constructor;[|exact Rows]. exists m,r,n,next. split;[exact Done|].
        rewrite (proj1 Done). exact (preserved_head _ _ _ _ _ _ Tree Keep Sub).
      * exists last,ret. split;[cbn [map app];now rewrite (proj1 Done),Eq|exact (conj Pair Halt)].
  - rewrite loop_constant in Run. destruct stop;discriminate.
Qed.
