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

Definition extends_replies (old new : replies) :=
  forall req s, old req = Some s -> new req = Some s.

Definition pending_cycle c :=
  match c with WaitingFor req => Some req | _ => None end.

Definition pending_loop exit :=
  match exit with AwaitTable req => Some req | _ => None end.

Definition fills_gap (new : replies) gap :=
  match gap with None => False | Some req => exists s, new req = Some s end.

Theorem replies_transitive : forall a b c, extends_replies a b -> extends_replies b c ->
  extends_replies a c.
Proof. intros * X Y req s E. exact (Y _ _ (X _ _ E)). Qed.

Theorem same_update : forall old new e out, extends_replies old new ->
  after_update old e = Some out ->
  ~fills_gap new (pending_cycle out) -> after_update new e = Some out.
Proof.
  intros * Ext. destruct e as [pc t|pc args t|pc r t];try (intros E _;exact E).
  destruct (Z.eq_dec pc 163) as [->|Other].
  - cbn [after_update]. destruct (old (erase_request t args)) as [u|] eqn:Call.
    + rewrite (Ext _ _ Call). auto.
    + injection 1 as <-. intro Gap. destruct (new (erase_request t args)) eqn:Reply;[|reflexivity].
      exfalso. apply Gap. eexists. exact Reply.
  - destruct pc as [|p|p];try discriminate.
    do 7 (destruct p as [p|p|];try discriminate).
    destruct p;try discriminate. exfalso. apply Other. reflexivity.
Qed.

Theorem same_cycle : forall old new m r out, extends_replies old new ->
  run_cycle old m r = Some out -> ~fills_gap new (pending_cycle out) ->
  run_cycle new m r = Some out.
Proof.
  intros * Ext. rewrite !cycle_insert. unfold after_insert.
  destruct (old (insert_request m r)) as [s|] eqn:I.
  - rewrite (Ext _ _ I). destruct (replay_row s);[apply same_update;exact Ext|discriminate].
  - injection 1 as <-. intro Gap. destruct (new (insert_request m r)) eqn:E;[|reflexivity].
    exfalso. apply Gap. eexists. exact E.
Qed.
