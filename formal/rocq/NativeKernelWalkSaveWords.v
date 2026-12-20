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
From CppL Require Import NativeKernelWalkProtected NativeKernelWalkKeptWords.
Import ListNotations.
Local Open Scope Z_scope.


(* Include the two halves of each constant and every word read by
   the epilogue, from the stack guard to the return address. *)
Definition saved_offsets : list Z := [96;104;112;120;128;136].
Definition walk_words s y :=
  [offset s 16; offset s 24; offset y 16; offset y 24] ++ map (frame_location s) saved_offsets.

Lemma saved_offset_ok : forall i, In i saved_offsets -> 96 <= i < 144 /\ (8 | i).
Proof.
  intros * Member. cbn [saved_offsets In] in Member.
  repeat destruct Member as [<-|Member];try contradiction.
  all: split;[lia|apply Z.mod_divide;[lia|reflexivity]].
Qed.

Lemma kept_saved : forall s y m n i, unchanged (walk_words s y) m n ->
  In i saved_offsets -> n (frame_location s i) = m (frame_location s i).
Proof.
  intros * K I. apply K. apply in_or_app. right. exact (in_map _ _ _ I).
Qed.

Lemma kept_constants : forall s y m n, unchanged (walk_words s y) m n ->
  read_wide n s = read_wide m s /\ read_wide n y = read_wide m y.
Proof.
  intros * K. unfold read_wide,low,high. split;f_equal;apply K;cbn [walk_words app In];tauto.
Qed.

Theorem dispatch_saved : forall s x y dst tls m r u pc,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> dispatch_from s x y dst tls m r u pc ->
  forall i, In i saved_offsets ->
    mem u (frame_location s i) = saved_empty s x y dst m r (tls 40) (frame_location s i).
Proof.
  intros * P M R G X (t & w & Start & Step) i Slot.
  destruct (trace_initial _ _ _ _ _ _ _ _ _ P X Start) as [-> (_ & S & Q & _)].
  pose proof (saved_machine_words _ _ _ _ _ _ _ P M R G) as W.
  destruct P as [Room Left Right Target AX AY AD].
  assert (Fit : field_fits (t 4)) by (rewrite S;now apply frames_hold_constant).
  assert (Rhs : field_fits (t 14)) by now rewrite Q.
  assert (Apart : separated (t 4) (t 14)) by (rewrite S,Q;now apply frames_away_from_rhs).
  destruct (bytes_dispatch t (pack (view (saved_empty s x y dst m r (tls 40)))) false false Fit Rhs Apart)
    as (v & Run & Copy & _).
  rewrite Step in Run. injection Run as <- _. rewrite Copy,S.
  destruct (saved_offset_ok _ Slot) as [Range Align].
  destruct (field_offsets _ (frames_hold_constant _ Room)) as (L & H & _).
  unfold copied,write_wide,put,frame_location.
  rewrite (proj2 (Z.eqb_neq (s+i) (offset s 24)) ltac:(lia)).
  rewrite (proj2 (Z.eqb_neq (s+i) (offset s 16)) ltac:(lia)).
  exact (pack_view _ _ W (frame_aligned _ _ Room Align)).
Qed.

Theorem pending_values : forall s x y dst tls m r u,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 ->
  replay_machine tls (caller_frame s x y dst m r) = Some (TablePending 89 u) ->
  dispatch_values s x y dst m r u /\
  forall i, In i saved_offsets ->
    mem u (frame_location s i) = saved_empty s x y dst m r (tls 40) (frame_location s i).
Proof.
  intros * P M R G X Run. pose proof (proj1 (proj1 (pending_table_exact _ _ _ _) Run)) as Step.
  split.
  - destruct (dispatch_table _ _ _ _ _ _ _ P M R G X) as (v & Hit & Values).
    rewrite Step in Hit. injection Hit as _ <-. exact Values.
  - exact (dispatch_saved _ _ _ _ _ _ _ _ _ P M R G X
      (proj1 (replay_dispatch_exact _ _ _ _ _ _ _ _ _) Step)).
Qed.
