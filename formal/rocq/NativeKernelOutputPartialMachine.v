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
From CppL Require Import NativeKernelOutputPartialRows NativeKernelTablePrepared NativeKernelWalkSummary NativeKernelOutputDifference.
Import ListNotations.
Local Open Scope Z_scope.

Lemma interrupted_resume : forall tls answer limit fuel entry visits stop,
  replay_subtraction tls answer limit fuel entry = Some (visits,interrupted_machine stop) ->
  exists u, replay_machine tls entry = Some (TablePending 89 u) /\
    table_loop answer limit fuel (mem u) (regs u) = Some (visits,interrupted_loop stop).
Proof.
  intros * Run. unfold replay_subtraction in Run.
  destruct (replay_machine tls entry) as [[pc c|tr b|pc u|direct]|] eqn:Start;
    try solve [destruct stop;discriminate Run].
  assert (pc = 89).
  { destruct pc as [|p|p];try discriminate Run.
    do 7 match goal with
    | x : positive |- _ => destruct x;try discriminate Run;try reflexivity
    end. }
  subst pc. apply resume_table_exact in Run as [exit [Loop End]].
  exists u. split;[reflexivity|]. destruct stop;cbn [interrupted_machine] in End.
  - apply finish_waiting in End. now subst exit.
  - apply finish_row_error in End. now subst exit.
Qed.

Local Opaque replay_machine run_loop start_cursor replay_subtraction.

Theorem partial_machine : forall s p q dst tls r t place n pc x y
    answer limit fuel visits stop,
  input_rep s p q dst tls n r place t pc x y ->
  inserts_zero answer -> framed_replies place t answer ->
  (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s p q dst n r) =
    Some (visits,interrupted_machine stop) ->
  let ws := machine_writes tls answer limit fuel (caller_frame s p q dst n r) in
  ordered_prefix visits (tree_order place t) /\ NoDup visits /\
  partial_rows answer n visits stop ws.
Proof.
  intros * (Entry & _ & _ & [Empty _] & _) Fresh Frame Bound Run.
  destruct (subtraction_classified _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Frame Bound Run)
    as [Prefix [Unique _]].
  split;[exact Prefix|]. split;[exact Unique|].
  destruct (interrupted_resume _ _ _ _ _ _ _ Run) as [u [Start Loop]].
  unfold machine_writes. rewrite Start. unfold table_writes.
  unfold table_loop in Loop. destruct (start_cursor _ _ _) as [st|] eqn:Seek;[|discriminate].
  destruct Entry as (Args & M & R & G & _ & Links & Clear).
  apply pending_table_exact in Start as [Start _]. apply replay_dispatch_exact in Start.
  pose proof (dispatch_tree_frame _ _ _ _ _ _ _ _ _ _ _ Args M R G Empty Start Clear) as Keep.
  assert (Sub : incl visits (tree_order place t)).
  { destruct Prefix as [tail Order]. rewrite Order. intros a Hit. apply in_or_app. now left. }
  exact (partial_loop _ _ _ _ _ _ _ _ _ _ Links Frame Fresh Keep
    (proj1 (seek_sound _ _ _ _ Seek)) Sub Loop).
Qed.
