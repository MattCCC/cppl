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
From CppL Require Import NativeKernelWalkResult NativeKernelWalkExternal NativeKernelWalkOutside.
Import ListNotations.
Local Open Scope Z_scope.


Local Opaque replay_machine replay_subtraction replay_direct table_loop.

Theorem last_bytes_defined : forall tls s e, last_layout s ->
  replay_direct tls 212 s = Some e -> byte_memory (last_bytes (as_stop e)).
Proof.
  intros * Layout Run. destruct e as [ip u|ip out tr].
  - exact (viewed_bytes _).
  - destruct (proj1 (direct_store_exact _ _ _ _ _ _) Run)
      as (v & target & Branch & Flag & Store).
    destruct (run_final _ (proj1 Layout)) as (t & Final & Post).
    rewrite Final in Branch. injection Branch as <- <-.
    pose proof (proj1 (proj2 Post)) as Check. rewrite Flag in Check.
    unfold last_target in Store. rewrite <- Check in Store.
    exact (stored_byte_memory _ _ _ (proj1 (proj1 (exit_store_exact _ _ _ _ _ _) Store))).
Qed.

Theorem completed_memory : forall s x y dst tls m r place t answer limit fuel visits e,
  entry_tree s x y dst tls m r place t -> framed_replies place t answer ->
  m x = 0 -> (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s x y dst m r) =
    Some (visits,ConstantStop e) ->
  byte_memory (last_bytes (as_stop e)).
Proof.
  intros * Entry Frame X Bound Run. pose proof Entry as (P & M & R & G & Root & _).
  destruct (Z.eq_dec (m y) 0) as [Y|Y].
  - destruct (empty_replay _ _ _ _ _ _ _ P M R G X Y) as (exit & Fast & Facts).
    rewrite (replay_direct_exit _ _ _ _ _ _ Fast) in Run. injection Run as _ ->.
    exact (stop_memory _ _ _ _ _ _ _ _ P M R G X Y (replay_observed _ _ _ _ _ _ _ _ Fast)).
  - assert (Nonempty : t <> Leaf) by (intros ->;exact (Y Root)).
    destruct (nonempty_replay _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Frame X Nonempty Bound Run)
      as (u & _ & _ & _ & _ & _ & _ & n & v & _ & Layout & _ & _ & Direct & _).
    exact (last_bytes_defined _ _ _ Layout Direct).
Qed.

Definition screened s q keys offer :=
  protect_offers (walk_words s q) (protect_offers keys offer).

Theorem screened_memory : forall s p q dst tls m r place t keys offer limit visits e,
  entry_tree s p q dst tls m r place t -> m p = 0 -> (cursor_bound t 3 <= limit)%nat ->
  guarded_subtraction tls place t (screened s q keys offer) limit (caller_frame s p q dst m r) =
    Some (visits,ConstantStop e) ->
  data_words (pack (last_bytes (as_stop e))) /\
  (forall a, In a keys -> outside_word s dst a -> pack (last_bytes (as_stop e)) a = m a).
Proof.
  intros * Entry X Bound Run.
  pose proof (checked_services_framed place t (screened s q keys offer)) as Frame.
  split.
  - exact (pack_words _ (completed_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Frame X Bound Run)).
  - exact (guarded_external_words _ _ _ _ _ _ _ _ _ _ _ _ _ _ keys Entry Frame
      (protected_safe _ _ _ _) (nested_protection _ _ _ _ _) X Bound Run).
Qed.
