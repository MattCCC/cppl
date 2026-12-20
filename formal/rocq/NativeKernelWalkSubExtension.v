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
From CppL Require Import NativeKernelWalkExtension NativeKernelWalkSameReplies NativeKernelWalkProgressive.
Import ListNotations.
Local Open Scope Z_scope.

Definition pending_result result :=
  match result with PendingService req => Some req | _ => None end.

Local Opaque replay_machine replay_direct run_loop table_loop.

Theorem finish_dependency : forall tls exit last,
  finish_traversal tls exit = Some last -> pending_result last = pending_loop exit.
Proof.
  intros tls [req|pc z|n u] last;cbn [finish_traversal].
  - injection 1 as <-. reflexivity.
  - injection 1 as <-. reflexivity.
  - destruct (replay_direct _ _ _);[injection 1 as <-;reflexivity|discriminate].
Qed.

Theorem resume_extension : forall old new tls limit fuel u visits last,
  extends_replies old new -> resume_table tls old limit fuel u = Some (visits,last) ->
  ~fills_gap new (pending_result last) ->
  resume_table tls new limit fuel u = Some (visits,last).
Proof.
  intros * Ext H Gap. apply resume_table_exact in H as (exit & E & F).
  rewrite (finish_dependency _ _ _ F) in Gap.
  apply resume_table_exact. exists exit.
  exact (conj (table_extension _ _ _ _ _ _ _ _ Ext E Gap) F).
Qed.

Theorem subtraction_extension : forall old new tls limit fuel entry visits last,
  extends_replies old new -> replay_subtraction tls old limit fuel entry = Some (visits,last) ->
  ~fills_gap new (pending_result last) ->
  replay_subtraction tls new limit fuel entry = Some (visits,last).
Proof.
  intros * Ext. unfold replay_subtraction.
  destruct (replay_machine tls entry) as [[pc c|tr b|pc u|e]|];try (intros E _;exact E).
  destruct pc as [|p|p];try discriminate.
  do 6 (destruct p as [p|p|];try discriminate).
  destruct p;try discriminate. exact (resume_extension _ _ _ _ _ _ _ _ Ext).
Qed.

Theorem subtraction_visits : forall old new tls limit fuel k entry xs ys last result,
  extends_replies old new ->
  replay_subtraction tls old limit fuel entry = Some (xs,last) ->
  replay_subtraction tls new limit k entry = Some (ys,result) -> ordered_prefix xs ys.
Proof.
  intros * Ext. unfold replay_subtraction.
  destruct (replay_machine tls entry) as [[pc c|tr b|pc u|e]|];try discriminate;
    try (injection 1 as <- _;intro;exists ys;reflexivity).
  destruct pc as [|p|p];try discriminate.
  do 6 (destruct p as [p|p|];try discriminate).
  destruct p;try discriminate. intros A B.
  apply resume_table_exact in A as (ex & Run & _). apply resume_table_exact in B as (ey & Hit & _).
  exact (table_prefix_extension _ _ _ _ _ _ _ _ _ _ _ Ext Run Hit).
Qed.

Theorem subtraction_change_needs_answer : forall old new tls limit fuel entry visits last,
  extends_replies old new -> replay_subtraction tls old limit fuel entry = Some (visits,last) ->
  replay_subtraction tls new limit fuel entry <> Some (visits,last) ->
  exists req s, last = PendingService req /\ new req = Some s.
Proof.
  intros * Ext H Changed. destruct last as [pc c|req|ip v|e].
  - exfalso. exact (Changed (subtraction_extension _ _ _ _ _ _ _ _ Ext H (fun x => x))).
  - destruct (new req) as [s|] eqn:Response;[exists req,s;auto|].
    exfalso. apply Changed. apply (subtraction_extension _ _ _ _ _ _ _ _ Ext H).
    intros [s B]. rewrite Response in B. discriminate B.
  - exfalso. exact (Changed (subtraction_extension _ _ _ _ _ _ _ _ Ext H (fun x => x))).
  - exfalso. exact (Changed (subtraction_extension _ _ _ _ _ _ _ _ Ext H (fun x => x))).
Qed.
