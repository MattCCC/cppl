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
From CppL Require Import NativeKernelWalkEpilogue NativeKernelWalkOriginal NativeKernelSysvReadout.
From CppL Require Import NativeKernelWalkResult NativeKernelWalkExternal.
Import ListNotations.
Local Open Scope Z_scope.


Local Opaque replay_machine replay_subtraction replay_direct table_loop.

Theorem guarded_external_words : forall s x y dst tls m r place t answer limit fuel visits e keys,
  entry_tree s x y dst tls m r place t -> framed_replies place t answer ->
  protects (walk_words s y) answer -> protects keys answer ->
  m x = 0 -> (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s x y dst m r) =
    Some (visits,ConstantStop e) ->
  forall a, In a keys -> outside_word s dst a -> pack (last_bytes (as_stop e)) a = m a.
Proof.
  intros * (P & M & R & G & Root & T & Clear) Frame Protected Caller X Bound Run a Member Far.
  destruct (Z.eq_dec (m y) 0) as [Y|Y].
  - destruct (empty_replay _ _ _ _ _ _ _ P M R G X Y) as (exit & Fast & Facts).
    rewrite (replay_direct_exit _ _ _ _ _ _ Fast) in Run. injection Run as _ ->.
    exact (direct_external_word _ _ _ _ _ _ _ _ _ P M R G X Y Far Fast).
  - assert (Nonempty : t <> Leaf) by (intros ->;exact (Y Root)).
    destruct (prefix_reaches_loop _ _ _ _ _ _ _ _ _ P M R G X Root T Clear Nonempty)
      as (u & Start & (Linked & _ & Pointer & Layout) & _ & Ready).
    destruct (pending_values _ _ _ _ _ _ _ _ P M R G X Start) as [_ Saved].
    pose proof (proj1 (proj1 (pending_table_exact _ _ _ _) Start)) as Step.
    pose proof (proj1 (replay_dispatch_exact _ _ _ _ _ _ _ _ _) Step) as Dispatch.
    rewrite (replay_right_loop _ _ _ _ _ _ Start) in Run.
    apply resume_table_exact in Run as [exit [Loop Finish]].
    apply finish_constant in Finish as (n & v & -> & End).
    destruct (loop_done _ _ _ _ _ _ _ _ _ _ Frame Linked Layout Nonempty Pointer Bound Loop)
      as (_ & _ & Final & _).
    pose proof (table_keeps_words _ _ _ _ _ _ _ _ Protected Loop) as Kept.
    pose proof (saved_across_walk s x y dst tls m r (mem u) n Saved Kept) as Restored.
    destruct (loop_done_stack _ _ _ _ _ _ _ _ _ _ Frame Linked Layout Nonempty Pointer Bound Loop)
      as (D & SP & _).
    destruct Ready as (D0 & SP0 & _).
    pose proof (eq_trans D D0) as Dest. pose proof (eq_trans SP SP0) as Stack.
    assert (Guard : tls 40 = guard_value (at_last_block n v)).
    { unfold guard_value,at_last_block. cbn [regs mem]. rewrite Stack.
      exact (eq_sym (proj1 (saved_restore _ _ _ _ _ _ _ _ (placement_stack _ _ _ _ P)
        (proj1 Final) Restored))). }
    assert (Outside : outside_word (v 4) (v 3) a) by now rewrite Stack,Dest.
    transitivity (n a);[exact (terminal_external_word _ _ _ a Final End Guard Outside)|].
    transitivity (mem u a).
    + exact (table_keeps_words _ _ _ _ _ _ _ _ Caller Loop a Member).
    + exact (dispatch_external _ _ _ _ _ _ _ _ _ P M R G X Dispatch a Far).
Qed.

Theorem nested_protection : forall keys extra place t offer,
  protects keys (protected_services extra place t (protect_offers keys offer)).
Proof.
  intros * req z Answer. apply protected_services_exact in Answer as [Services _].
  exact (protected_safe keys place t offer req z Services).
Qed.
