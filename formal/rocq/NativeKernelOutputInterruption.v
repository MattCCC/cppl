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
Import ListNotations.
Local Open Scope Z_scope.

(* The interrupted key has been visited but is not part of the list of
   completed updates. A missing erase response is distinct from a
   successful release. *)
Inductive interruption :=
| MissingService (req : table_request)
| OverflowEdge (pc : Z) (u : cpu).

Definition interrupted_loop stop :=
  match stop with
  | MissingService req => AwaitTable req
  | OverflowEdge pc u => RowErrorEdge pc u
  end.
Definition interrupted_machine stop :=
  match stop with
  | MissingService req => PendingService req
  | OverflowEdge pc u => CoefficientStop pc u
  end.

Definition halted_at (answer : replies) m (r : bank) stop :=
  match stop with
  | MissingService req =>
    answer req = None /\
    (req = insert_request m r \/
     exists s args u, answer (insert_request m r) = Some s /\
       replay_row s = Some (RowRemove 163 args u) /\ req = erase_request u args /\
       read_wide m (r 15) = 0 /\ read_wide (mem u) (regs s 0) = 0)
  | OverflowEdge pc u =>
    pc = 442 /\ ~ fits_i128 (-read_wide m (r 15)) /\
    exists s, answer (insert_request m r) = Some s /\
      replay_row s = Some (RowOverflow pc u) /\
      read_wide (mem u) (regs s 0) = convert (KI 128) (-read_wide m (r 15))
  end.

Lemma pending_detail : forall answer m r req, inserts_zero answer ->
  run_cycle answer m r = Some (WaitingFor req) ->
  halted_at answer m r (MissingService req).
Proof.
  intros * Fresh Run.
  destruct (answer (insert_request m r)) as [s|] eqn:Reply.
  - destruct (waiting_after_insert _ _ _ _ _ Fresh Reply Run) as [Zero [Remove Absent]].
    split;[exact Absent|]. right.
    pose proof (proj1 (Fresh _ _ _ Reply)) as Words.
    destruct (proj2 (fresh_removal _ _ _ _ Fresh Reply) Zero) as (args & u & Row).
    pose proof (proj2 (row_output _ _ Words Row)) as Post.
    rewrite (supplied_insert _ _ _ _ _ Reply Row) in Run. cbn [after_update] in Run.
    destruct (answer (erase_request u args));[discriminate|]. injection Run as <-.
    exists s,args,u. split;[exact Reply|]. split;[exact Row|]. split;[reflexivity|].
    split;[exact Zero|]. destruct Post as (_ & _ & Value & _). cbn [row_cpu] in Value.
    rewrite (fresh_delta _ _ _ _ Fresh Reply),Zero in Value. exact Value.
  - rewrite (missing_insert _ _ _ Reply) in Run. injection Run as <-.
    split;[exact Reply|now left].
Qed.

Lemma overflow_detail : forall place t answer m r pc u, framed_replies place t answer ->
  inserts_zero answer -> linked_tree m place 0 t ->
  run_cycle answer m r = Some (CoefficientError pc u) ->
  halted_at answer m r (OverflowEdge pc u).
Proof.
  intros * Frame Fresh Tree Run.
  destruct (stopped_out_of_range _ _ _ _ _ _ _ Frame Fresh Tree Run) as
    (Site & Bad & s & Reply & _ & Value).
  split;[exact Site|]. split;[exact Bad|]. exists s. split;[exact Reply|].
  split;[|exact Value].
  destruct (proj2 (fresh_overflow _ _ _ _ Fresh Reply) Bad) as [v Row].
  rewrite (cycle_overflow _ _ _ _ _ _ Reply Row) in Run. injection Run as <- <-. exact Row.
Qed.
