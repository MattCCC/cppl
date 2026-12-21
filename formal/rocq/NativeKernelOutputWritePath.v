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
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint collect_writes answer limit (fuel : nat) m st : list row_write :=
  match fuel,st with
  | S k,AtInstruction 104 r _ =>
    match run_cycle answer m r, record_write answer m r with
    | Some (AdvanceFrom n next),Some w =>
      match next_cursor n limit next with
      | Some u => w :: collect_writes answer limit k n u
      | None => []
      end
    | _,_ => []
    end
  | _,_ => []
  end.

(* Both instruction boundaries and the intervening successor search
   are part of the trace. There is no ticket or placement premise. *)
Inductive write_path (answer : replies) (limit : nat) :
    bank -> walk_state -> list row_write -> bank -> bank -> Prop :=
| WritesDone : forall m r zf,
    write_path answer limit m (AtInstruction 212 r zf) [] m r
| WritesNext : forall m r zf w n next u ws last ret,
    completed_write answer m r w n next ->
    next_cursor n limit next = Some u ->
    write_path answer limit n u ws last ret ->
    write_path answer limit m (AtInstruction 104 r zf) (w :: ws) last ret.

Local Opaque run_cycle next_cursor record_write.

Theorem loop_writes : forall place t answer limit fuel m st visits last ret,
  framed_replies place t answer -> at_boundary st = true ->
  run_loop answer limit fuel m st = Some (visits,AtConstant last ret) ->
  let ws := collect_writes answer limit fuel m st in
  visits = map read_site ws /\ write_path answer limit m st ws last ret.
Proof.
  intros place t answer limit fuel. induction fuel as [|k IH];
    intros m [pc r zf|sym ip r] visits last ret Frame B Run;
    try discriminate B;apply boundary_pc in B as [->| ->].
  - discriminate Run.
  - rewrite loop_constant in Run. injection Run as <- <- <-. split;[reflexivity|constructor].
  - cbn [run_loop] in Run.
    destruct (run_cycle answer m r) as [[req|ip v|n next]|] eqn:C;try discriminate Run.
    destruct (next_cursor n limit next) as [u|] eqn:Next;[|discriminate].
    destruct (run_loop answer limit k n u) as [[ys exit]|] eqn:Step;[|discriminate].
    injection Run as <- ->. destruct (cycle_write _ _ _ _ _ _ _ Frame C) as (w & Record & Done).
    destruct (IH _ _ _ _ _ Frame (cursor_boundary _ _ _ _ Next) Step) as [Sites Path].
    cbn [collect_writes]. rewrite C,Record,Next. split.
    + cbn [map]. now rewrite (proj1 Done),Sites.
    + econstructor;[exact Done|exact Next|exact Path].
  - rewrite loop_constant in Run. injection Run as <- <- <-. split;[reflexivity|constructor].
Qed.
