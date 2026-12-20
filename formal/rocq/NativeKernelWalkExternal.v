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
From CppL Require Import NativeKernelWalkResult.
Import ListNotations.
Local Open Scope Z_scope.


(* Eight bytes of an aligned external word can be read back through
   the byte view, including the bytes after the first address. *)
Definition outside_word s dst a :=
  (8 | a) /\ outside_frames s a 8 /\ (a+8 <= dst \/ dst+64 <= a).

Theorem caller_octets : forall s dst a, outside_word s dst a ->
  forall i, 0 <= i < 8 -> beyond_frames s (a+i) /\ untouched_result dst (a+i).
Proof.
  intros * (_ & Far & Away) i Range. split.
  - unfold beyond_frames. unfold outside_frames in Far. lia.
  - apply result_outside. lia.
Qed.

Theorem dispatch_external : forall s x y dst tls m r u pc,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> dispatch_from s x y dst tls m r u pc ->
  forall a, outside_word s dst a -> mem u a = m a.
Proof.
  intros * P M R G X (t & w & Start & Step) a (Align & Far & _).
  destruct (trace_initial _ _ _ _ _ _ _ _ _ P X Start) as [-> (_ & S & Q & _)].
  pose proof (saved_machine_words _ _ _ _ _ _ _ P M R G) as W.
  destruct P as [Room Left Right Target AX AY AD].
  assert (Fit : field_fits (t 4)) by (rewrite S;now apply frames_hold_constant).
  assert (Rhs : field_fits (t 14)) by now rewrite Q.
  assert (Apart : separated (t 4) (t 14)) by (rewrite S,Q;now apply frames_away_from_rhs).
  destruct (bytes_dispatch t (pack (view (saved_empty s x y dst m r (tls 40)))) false false Fit Rhs Apart)
    as (v & Run & Copy & _).
  rewrite Step in Run. injection Run as <- _. rewrite Copy,S.
  destruct (field_offsets _ (frames_hold_constant _ Room)) as (L & H & _).
  unfold copied. rewrite write_frame, (pack_view _ _ W Align).
  - pose proof (empty_save_away s x y dst m r (tls 40) a 8 Far 0 ltac:(lia)) as Eq.
    now rewrite Z.add_0_r in Eq.
  - unfold outside_frames in Far. lia.
  - unfold outside_frames in Far. lia.
Qed.

Local Opaque replay_direct.

Theorem terminal_outside : forall tls s e,
  last_layout s -> replay_direct tls 212 s = Some e ->
  tls 40 = guard_value s ->
  forall a, beyond_frames (regs s 4) a -> untouched_result (regs s 3) a ->
    last_bytes (as_stop e) a = view (mem s) a.
Proof.
  intros * Layout Run Guard a Away Untouched.
  assert (Outside : a < regs s 4+16 \/ regs s 4+32 <= a) by (unfold beyond_frames in Away;lia).
  destruct (in_kind (KI 128) (last_delta s)) eqn:Test.
  - destruct (loop_success _ _ Layout (proj1 (fits_i128_exact _) Test) Guard)
      as (v & out & r & _ & _ & [_ [_ [_ Keep]]] & Step & _).
    rewrite Step in Run. injection Run as <-. exact (eq_trans (Keep _ Untouched Outside) (pack_view_ext _ _ (proj1 Layout))).
  - assert (Bad : ~ fits_i128 (last_delta s)) by (rewrite <- fits_i128_exact;congruence).
    destruct (loop_overflow tls s Layout Bad) as [t [Step Post]].
    rewrite Step in Run. injection Run as <-.
    exact (final_frame _ _ Post (proj1 Layout) (proj1 (proj2 Layout)) _ Outside).
Qed.

Theorem terminal_external_word : forall tls s e a,
  last_layout s -> replay_direct tls 212 s = Some e -> tls 40 = guard_value s ->
  outside_word (regs s 4) (regs s 3) a ->
  pack (last_bytes (as_stop e)) a = mem s a.
Proof.
  intros * Layout Run Guard Far. transitivity (pack (view (mem s)) a).
  - unfold pack. f_equal. apply unchanged_octets. intros i R.
    change (a <= i < a+8) in R.
    destruct (caller_octets _ _ _ Far (i-a) ltac:(lia)) as [Away Untouched].
    replace (a + (i-a)) with i in Away,Untouched by lia.
    exact (terminal_outside _ _ _ Layout Run Guard _ Away Untouched).
  - exact (pack_view _ _ (proj1 Layout) (proj1 Far)).
Qed.

Theorem direct_external_word : forall s x y dst tls m r e a,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 -> outside_word s dst a ->
  replay_machine tls (caller_frame s x y dst m r) = Some (CompletedBlock e) ->
  pack (last_bytes (as_stop e)) a = m a.
Proof.
  intros * P M R G X Y Far Run. transitivity (pack (view m) a).
  - unfold pack. f_equal. apply unchanged_octets. intros i B.
    change (a <= i < a+8) in B.
    destruct (caller_octets _ _ _ Far (i-a) ltac:(lia)) as [Away Untouched].
    replace (a + (i-a)) with i in Away,Untouched by lia.
    exact (last_bytes_frame _ _ _ _ _ _ _ _ P M R G X Y (replay_observed _ _ _ _ _ _ _ _ Run)
      _ Away Untouched).
  - exact (pack_view _ _ M (proj1 Far)).
Qed.
