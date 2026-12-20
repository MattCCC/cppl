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
From CppL Require Import NativeKernelWalkProtected.
Import ListNotations.
Local Open Scope Z_scope.


Definition cycle_mem out :=
  match out with
  | WaitingFor req => request_mem req
  | CoefficientError _ s => mem s
  | AdvanceFrom n _ => n
  end.

Definition terminal_mem out :=
  match out with
  | AwaitTable req => request_mem req
  | RowErrorEdge _ s => mem s
  | AtConstant n _ => n
  end.

Local Opaque replay_row run_cycle next_cursor start_cursor.

Theorem row_keeps_words : forall keys s e,
  data_words (mem s) -> away_from_writes keys (regs s 0) ->
  replay_row s = Some e -> unchanged keys (mem s) (mem (row_cpu e)).
Proof.
  intros * M Away Run a Member. destruct (Away a Member) as [L H].
  destruct (proj2 (row_output _ _ M Run)) as (_ & _ & _ & _ & Frame).
  exact (Frame a L H).
Qed.

Theorem cycle_keeps_words : forall keys answer m r out,
  protects keys answer -> run_cycle answer m r = Some out ->
  unchanged keys m (cycle_mem out).
Proof.
  intros * Safe Run. rewrite cycle_insert in Run. unfold after_insert in Run.
  destruct (answer (insert_request m r)) as [s|] eqn:Ins.
  - destruct (Safe _ _ Ins) as (M & Keep & Dest).
    destruct (replay_row s) as [e|] eqn:Row;[|discriminate Run].
    pose proof (unchanged_chain _ _ _ _ Keep (row_keeps_words _ _ _ M Dest Row)) as Update.
    pose proof (row_exit_addresses _ _ M Row) as Pc.
    destruct e as [pc u|pc args u|pc next u]; cbn in Pc;subst pc.
    + injection Run as <-. exact Update.
    + cbn [after_update] in Run.
      destruct (answer (erase_request u args)) as [after|] eqn:Rem;injection Run as <-.
      * exact (unchanged_chain _ _ _ _ Update (proj1 (proj2 (Safe _ _ Rem)))).
      * exact Update.
    + injection Run as <-. exact Update.
  - injection Run as <-. intros a Member. reflexivity.
Qed.

Theorem loop_keeps_words : forall keys answer limit fuel m st xs terminal,
  protects keys answer -> at_boundary st = true ->
  run_loop answer limit fuel m st = Some (xs,terminal) ->
  unchanged keys m (terminal_mem terminal).
Proof.
  intros keys answer limit fuel. induction fuel as [|fuel IH]; intros m [pc r zf|sym ret r] xs term Safe B Run;
    try discriminate B;apply boundary_pc in B as [->| ->].
  - discriminate Run.
  - rewrite loop_constant in Run. injection Run as <- <-. intros a Member. reflexivity.
  - cbn [run_loop] in Run.
    destruct (run_cycle answer m r) as [[req|pc z|n next]|] eqn:C;[| | |discriminate Run].
    + injection Run as <- <-. exact (cycle_keeps_words _ _ _ _ _ Safe C).
    + injection Run as <- <-. exact (cycle_keeps_words _ _ _ _ _ Safe C).
    + destruct (next_cursor n limit next) as [s|] eqn:N;[|discriminate Run].
      destruct (run_loop answer limit fuel n s) as [[ys last]|] eqn:Step;[|discriminate Run].
      injection Run as <- <-.
      exact (unchanged_chain keys m n _ (cycle_keeps_words _ _ _ _ _ Safe C)
        (IH _ _ _ _ Safe (cursor_boundary _ _ _ _ N) Step)).
  - rewrite loop_constant in Run. injection Run as <- <-. intros a Member. reflexivity.
Qed.

Theorem table_keeps_words : forall keys answer limit fuel m r xs terminal,
  protects keys answer -> table_loop answer limit fuel m r = Some (xs,terminal) ->
  unchanged keys m (terminal_mem terminal).
Proof.
  intros * Safe Done. unfold table_loop in Done.
  destruct (start_cursor m limit r) as [st|] eqn:S;[|discriminate Done].
  exact (loop_keeps_words _ _ _ _ _ _ _ _ Safe (proj1 (seek_sound _ _ _ _ S)) Done).
Qed.
