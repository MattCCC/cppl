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
From CppL Require Import NativeKernelWalkExtension.
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque run_cycle next_cursor.
Theorem loop_extension : forall old new limit fuel m st xs terminal,
  extends_replies old new -> at_boundary st = true ->
  run_loop old limit fuel m st = Some (xs,terminal) ->
  ~fills_gap new (pending_loop terminal) ->
  run_loop new limit fuel m st = Some (xs,terminal).
Proof.
  intros old new limit fuel. induction fuel as [|fuel IH];intros m [pc r zf|sym ret r] xs term Ext B E Gap;
    try discriminate B;apply boundary_pc in B as [->| ->].
  - discriminate E.
  - rewrite loop_constant in E. rewrite loop_constant. exact E.
  - cbn [run_loop] in E. destruct (run_cycle old m r) as [[req|ip u|n next]|] eqn:C;
      [| | |discriminate E].
    + injection E as <- <-. apply loop_wait. exact (same_cycle _ _ _ _ _ Ext C Gap).
    + injection E as <- <-. apply loop_error. exact (same_cycle _ _ _ _ _ Ext C Gap).
    + destruct (next_cursor n limit next) as [s|] eqn:N;[|discriminate E].
      destruct (run_loop old limit fuel n s) as [[ys last]|] eqn:Step;[|discriminate E].
      injection E as <- <-.
      assert (NoGap : ~fills_gap new (pending_cycle (AdvanceFrom n next))) by exact (fun h => h).
      exact (loop_cons _ _ _ _ _ zf _ _ _ _ _ (same_cycle _ _ _ _ _ Ext C NoGap) N
        (IH _ _ _ _ Ext (cursor_boundary _ _ _ _ N) Step Gap)).
  - rewrite loop_constant in E. rewrite loop_constant. exact E.
Qed.

Theorem table_extension : forall old new limit fuel m r xs terminal,
  extends_replies old new -> table_loop old limit fuel m r = Some (xs,terminal) ->
  ~fills_gap new (pending_loop terminal) ->
  table_loop new limit fuel m r = Some (xs,terminal).
Proof.
  intros * Ext. unfold table_loop,start_cursor. destruct (seek _ _ _) as [st|] eqn:S;[|discriminate].
  exact (loop_extension _ _ _ _ _ _ _ _ Ext (proj1 (seek_sound _ _ _ _ S))).
Qed.

Theorem extension_keeps_success : forall old new limit fuel m r xs n u,
  extends_replies old new -> table_loop old limit fuel m r = Some (xs,AtConstant n u) ->
  table_loop new limit fuel m r = Some (xs,AtConstant n u).
Proof. intros * Ext E. exact (table_extension _ _ _ _ _ _ _ _ Ext E (fun h => h)). Qed.

Theorem extension_keeps_failure : forall old new limit fuel m r xs pc u,
  extends_replies old new -> table_loop old limit fuel m r = Some (xs,RowErrorEdge pc u) ->
  table_loop new limit fuel m r = Some (xs,RowErrorEdge pc u).
Proof. intros * Ext E. exact (table_extension _ _ _ _ _ _ _ _ Ext E (fun h => h)). Qed.

Theorem extension_changed : forall old new limit fuel m r xs terminal,
  extends_replies old new -> table_loop old limit fuel m r = Some (xs,terminal) ->
  table_loop new limit fuel m r <> Some (xs,terminal) ->
  exists req s, terminal = AwaitTable req /\ new req = Some s.
Proof.
  intros * Ext E Changed. destruct terminal as [req|pc u|n r'].
  - destruct (new req) as [s|] eqn:Reply;[exists req,s;auto|].
    exfalso. apply Changed. apply (table_extension _ _ _ _ _ _ _ _ Ext E).
    intros [s V]. rewrite Reply in V. discriminate V.
  - exfalso. exact (Changed (extension_keeps_failure _ _ _ _ _ _ _ _ _ Ext E)).
  - exfalso. exact (Changed (extension_keeps_success _ _ _ _ _ _ _ _ _ Ext E)).
Qed.
