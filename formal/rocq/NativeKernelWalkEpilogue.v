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
From CppL Require Import NativeKernelWalkProtected NativeKernelWalkKeptWords NativeKernelWalkSaveWords.
Import ListNotations.
Local Open Scope Z_scope.


Definition saved_state s x y dst (tls m r n : bank) :=
  forall i, In i saved_offsets ->
    n (frame_location s i) = saved_empty s x y dst m r (tls 40) (frame_location s i).

Theorem saved_across_walk : forall s x y dst tls m r n u,
  saved_state s x y dst tls m r n -> unchanged (walk_words s y) n u ->
  saved_state s x y dst tls m r u.
Proof.
  intros * Prior Keep i Slot. rewrite (kept_saved _ _ _ _ i Keep Slot). exact (Prior _ Slot).
Qed.

Theorem saved_restore : forall s x y dst tls m r n,
  room_for_frames s -> data_words n -> saved_state s x y dst tls m r n ->
  let b := pack (view n) in
  b (offset s 96) = tls 40 /\ b (offset s 104) = r 3 /\
  b (offset s 112) = r 12 /\ b (offset s 120) = r 14 /\
  b (offset s 128) = r 15 /\ b (offset s 136) = m (frame_location s 136).
Proof.
  intros * Room W Keep. cbv zeta.
  destruct (empty_save_stack s x y dst m r (tls 40)) as (_ & G & B & L & H & A & Ret).
  repeat rewrite (restored_word _ _ _ Room W) by (first [lia|apply Z.mod_divide;[lia|reflexivity]]).
  repeat split;rewrite Keep by (cbn [saved_offsets In];tauto);assumption.
Qed.

Definition protected_exit s dst (m r : bank) delta e :=
  match e with
  | TakenOverflow pc t =>
      pc = 246 /\ ~ fits_i128 delta /\
      read_wide (mem t) s = convert (KI 128) delta /\ data_words (mem t)
  | StoredExit pc out tr =>
      pc = 407 /\ fits_i128 delta /\
      (exists root, returned_bytes out dst root delta) /\
      match tr with
      | GuardFailure _ => False
      | Back target final =>
          target = m (frame_location s 136) /\ preserved_registers s dst r final
      end
  end.

Theorem protected_terminal : forall s x y dst tls m r n u delta e,
  room_for_frames s -> data_words n -> saved_state s x y dst tls m r n ->
  regs u 3 = dst -> regs u 4 = s -> mem u = n ->
  last_delta u = delta -> last_exit tls u e -> protected_exit s dst m r delta e.
Proof.
  intros * Room W Keep D SP N Diff Exit.
  destruct e as [pc t|pc out tr].
  - destruct Exit as [Here [Bad [_ [_ [Value [Wout _]]]]]].
    rewrite SP,Diff in Value. rewrite Diff in Bad.
    exact (conj Here (conj Bad (conj Value Wout))).
  - destruct Exit as (Here & Fits & Bytes & Result).
    rewrite D,Diff in Bytes. rewrite Diff in Fits.
    split;[exact Here|]. split;[exact Fits|]. split;[eexists;exact Bytes|].
    destruct (saved_restore _ _ _ _ _ _ _ _ Room W Keep) as (G & B & L & H & A & Ret).
    unfold guard_value,saved_pc,resumed in Result.
    destruct tr;rewrite SP,N in Result.
    + destruct Result as [Fail _]. exact (Fail (eq_sym G)).
    + destruct Result as (_ & Target & R0 & R4 & R3 & R12 & R14 & R15).
      assert (Top : offset s 144 = frame_location s 144).
      { unfold offset. exact (Z.mod_small _ _ (frame_index_word s 144 Room ltac:(lia))). }
      rewrite D in R0. unfold preserved_registers. repeat split;congruence.
Qed.
