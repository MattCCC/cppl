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
Import ListNotations.
Local Open Scope Z_scope.

(* Trace the actual insert response and the exit of the coefficient
   instructions. The register file supplies the slot address. *)
Record row_write := RowWrite {
  read_site : Z;
  insert_state : cpu;
  write_exit : row_exit
}.

Definition write_site w := regs (insert_state w) 0.
Definition calls_erase w :=
  match write_exit w with RowRemove _ _ _ => true | _ => false end.

Definition record_write (answer : replies) m (r : bank) :=
  match answer (insert_request m r) with
  | None => None
  | Some s => option_map (RowWrite (r 15) s) (replay_row s)
  end.

Definition completed_write (answer : replies) m (r : bank) w n next :=
  let s := insert_state w in
  let e := write_exit w in
  read_site w = r 15 /\ answer (insert_request m r) = Some s /\
  replay_row s = Some e /\ after_update answer e = Some (AdvanceFrom n next) /\
  execute coefficient_code 117 s = Some (row_cpu e,coefficient_pc s) /\
  coefficient_post s (row_cpu e) /\ in_kind (KI 128) (coefficient_delta s) = true /\
  calls_erase w = Z.eqb (coefficient_delta s) 0.

Local Opaque replay_row.

Theorem cycle_write : forall place t answer m r n next,
  framed_replies place t answer -> run_cycle answer m r = Some (AdvanceFrom n next) ->
  exists w, record_write answer m r = Some w /\ completed_write answer m r w n next.
Proof.
  intros * Frame Step. rewrite cycle_insert in Step. unfold after_insert in Step.
  destruct (answer (insert_request m r)) as [s|] eqn:Reply;[|discriminate].
  destruct (replay_row s) as [e|] eqn:Row;[|discriminate].
  pose proof (proj1 (Frame _ _ Reply)) as Words.
  destruct (row_output _ _ Words Row) as [Eq Post].
  exists (RowWrite (r 15) s e). split.
  - unfold record_write. now rewrite Reply,Row.
  - cbn [completed_write insert_state write_exit read_site].
    split;[reflexivity|]. split;[exact Reply|]. split;[exact Row|]. split;[exact Step|].
    split;[exact (row_store_trace _ _ Words Row)|]. split;[exact Post|].
    unfold expected_row in Eq. cbv zeta in Eq.
    destruct (in_kind (KI 128) (coefficient_delta s)) eqn:Fit.
    + split;[exact Fit|]. unfold calls_erase. cbn [write_exit insert_state].
      destruct (Z.eqb (coefficient_delta s) 0);rewrite Eq;reflexivity.
    + rewrite Eq in Step. discriminate.
Qed.

Lemma write_removal : forall answer m r w n next, completed_write answer m r w n next ->
  calls_erase w = true ->
  exists args u after, write_exit w = RowRemove 163 args u /\
    answer (erase_request u args) = Some after /\ n = mem after /\ next = regs after.
Proof.
  intros * (_ & _ & _ & Advance & _ & _ & Fit & Erase) Drop.
  rewrite Drop in Erase. unfold calls_erase in Drop.
  destruct (write_exit w) as [|pc args u|] eqn:Exit;try discriminate Drop.
  assert (pc = 163).
  { destruct pc as [|p|p];try discriminate Advance.
    do 8 match goal with
    | x : positive |- _ => destruct x;try discriminate Advance;try reflexivity
    end. }
  subst pc.
  cbn [after_update] in Advance. destruct (answer (erase_request u args)) as [after|] eqn:Reply;
      [|discriminate]. injection Advance as <- <-.
    exists args,u,after. auto.
Qed.
