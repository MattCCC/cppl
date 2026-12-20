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
Import ListNotations.
Local Open Scope Z_scope.

Theorem cursor_boundary : forall m limit r st, next_cursor m limit r = Some st ->
  at_boundary st = true.
Proof. intros * E. exact (proj1 (seek_sound _ _ _ _ E)). Qed.

Local Opaque run_cycle next_cursor.
Theorem loop_clock : forall answer limit fuel m st xs terminal,
  at_boundary st = true -> run_loop answer limit fuel m st = Some (xs,terminal) ->
  (length xs <= fuel)%nat /\
  forall k, (length xs <= k)%nat -> run_loop answer limit k m st = Some (xs,terminal).
Proof.
  intros answer limit fuel. induction fuel as [|fuel IH];intros m [pc r zf|sym ret r] xs term B E;
    try discriminate B;apply boundary_pc in B as [->| ->].
  - discriminate E.
  - rewrite loop_constant in E. injection E as <- <-. split;[cbn;lia|intros;apply loop_constant].
  - cbn [run_loop] in E. destruct (run_cycle answer m r) as [[req|ip u|n next]|] eqn:C;
      [| | |discriminate E].
    + injection E as <- <-. split;[cbn;lia|].
      intros [|k] Len;[cbn in Len;lia|]. exact (loop_wait _ _ _ _ _ _ _ C).
    + injection E as <- <-. split;[cbn;lia|].
      intros [|k] Len;[cbn in Len;lia|]. exact (loop_error _ _ _ _ _ _ _ _ C).
    + destruct (next_cursor n limit next) as [s|] eqn:N;[|discriminate E].
      destruct (run_loop answer limit fuel n s) as [[ys last]|] eqn:Step;[|discriminate E].
      injection E as <- <-. destruct (IH _ _ _ _ (cursor_boundary _ _ _ _ N) Step) as [Bound Stable].
      split;[cbn [length];lia|]. intros [|k] Len;[cbn in Len;lia|].
      cbn [length] in Len. exact (loop_cons _ _ _ _ _ _ _ _ _ _ _ C N (Stable k ltac:(lia))).
  - rewrite loop_constant in E. injection E as <- <-. split;[cbn;lia|intros;apply loop_constant].
Qed.

Theorem loop_minimum : forall answer limit fuel m st xs terminal,
  at_boundary st = true -> run_loop answer limit fuel m st = Some (xs,terminal) ->
  forall k, run_loop answer limit k m st = Some (xs,terminal) <-> (length xs <= k)%nat.
Proof.
  intros * B E k. split.
  - intro H. exact (proj1 (loop_clock _ _ _ _ _ _ _ B H)).
  - exact (proj2 (loop_clock _ _ _ _ _ _ _ B E) k).
Qed.

Theorem loop_results_unique : forall answer limit m st fuel k xs ys terminal last,
  at_boundary st = true -> run_loop answer limit fuel m st = Some (xs,terminal) ->
  run_loop answer limit k m st = Some (ys,last) -> xs=ys /\ terminal=last.
Proof.
  intros * B E H. destruct (loop_clock _ _ _ _ _ _ _ B E) as [L A].
  destruct (loop_clock _ _ _ _ _ _ _ B H) as [K C].
  specialize (A (fuel+k)%nat ltac:(lia)). specialize (C (fuel+k)%nat ltac:(lia)).
  rewrite A in C. injection C as -> ->. auto.
Qed.

Theorem loop_short : forall answer limit fuel m st xs terminal,
  at_boundary st = true -> run_loop answer limit fuel m st = Some (xs,terminal) ->
  forall k, run_loop answer limit k m st = None <-> (k < length xs)%nat.
Proof.
  intros * B E k. split.
  - intro Short. destruct (Nat.lt_ge_cases k (length xs)) as [Less|Ge];[exact Less|].
    rewrite (proj2 (loop_minimum _ _ _ _ _ _ _ B E k) Ge) in Short. discriminate Short.
  - intro Less. destruct (run_loop answer limit k m st) as [[ys last]|] eqn:H;[|reflexivity].
    destruct (loop_results_unique _ _ _ _ _ _ _ _ _ _ B E H) as [<- <-].
    pose proof (proj1 (loop_clock _ _ _ _ _ _ _ B H)). lia.
Qed.
