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
Import ListNotations.
Local Open Scope Z_scope.

Definition table_writes answer limit fuel u :=
  match start_cursor (mem u) limit (regs u) with
  | Some st => collect_writes answer limit fuel (mem u) st
  | None => []
  end.

Definition machine_writes tls answer limit fuel entry :=
  match replay_machine tls entry with
  | Some (TablePending 89 u) => table_writes answer limit fuel u
  | _ => []
  end.

Definition machine_path tls answer limit entry ws e :=
  (replay_machine tls entry = Some (CompletedBlock e) /\ ws = []) \/
  exists u st m r,
    replay_machine tls entry = Some (TablePending 89 u) /\
    start_cursor (mem u) limit (regs u) = Some st /\
    write_path answer limit (mem u) st ws m r /\
    replay_direct tls 212 (at_last_block m r) = Some e.

Local Opaque start_cursor run_loop replay_machine replay_direct resume_table.

Theorem replay_writes : forall place t tls answer limit fuel entry visits e,
  framed_replies place t answer ->
  replay_subtraction tls answer limit fuel entry = Some (visits,ConstantStop e) ->
  let ws := machine_writes tls answer limit fuel entry in
  visits = map read_site ws /\ machine_path tls answer limit entry ws e.
Proof.
  intros * Frame Run. unfold replay_subtraction in Run. unfold machine_writes,machine_path.
  destruct (replay_machine tls entry) as [[pc c|tr b|pc u|direct]|] eqn:Start;try discriminate Run.
  - assert (pc = 89).
    { destruct pc as [|p|p];try discriminate Run.
      do 7 match goal with
      | x : positive |- _ => destruct x;try discriminate Run;try reflexivity
      end. }
    subst pc. apply resume_table_exact in Run as [exit [Loop End]].
    apply finish_constant in End as (m & r & -> & Final).
    unfold table_loop in Loop. unfold table_writes.
    destruct (start_cursor _ _ _) as [st|] eqn:Cursor;[|discriminate].
    destruct (loop_writes _ _ _ _ _ _ _ _ _ _ Frame (proj1 (seek_sound _ _ _ _ Cursor)) Loop)
      as [Sites Path].
    split;[exact Sites|]. right. exists u,st,m,r.
    split;[reflexivity|]. exact (conj Cursor (conj Path Final)).
  - injection Run as <- <-. split;[reflexivity|]. left. now split.
Qed.

Definition recorded_rows s p q dst tls r offer t place n :=
  machine_writes tls (checked_services place t offer) (cursor_bound t 3)
    (length (rows t)) (caller_frame s p q dst n r).

Theorem machine_stores : forall s p q dst tls r offer t place n visits e,
  machine_at s p q dst tls r offer t place n = Some (visits,ConstantStop e) ->
  let ws := recorded_rows s p q dst tls r offer t place n in
  visits = map read_site ws /\
  machine_path tls (checked_services place t offer) (cursor_bound t 3)
    (caller_frame s p q dst n r) ws e.
Proof.
  intros * Run.
  exact (replay_writes _ _ _ _ _ _ _ _ _ (checked_services_framed place t offer) Run).
Qed.
