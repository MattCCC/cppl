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
From CppL Require Import NativeKernelOutputCoefficients NativeKernelWalkSummary NativeKernelTablePrepared NativeKernelLinear NativeKernelByteGuard NativeKernelWalkOffers NativeKernelWalkOutput.
From CppL Require Import NativeKernelWalkProtected NativeKernelByteCoverage.
Import ListNotations.
Local Open Scope Z_scope.

Definition updated_pair w := read_pair_at (mem (row_cpu (write_exit w))) (write_site w).
Definition emitted_pairs ws :=
  map updated_pair (filter (fun w => negb (calls_erase w)) ws).

Theorem written_difference : forall D ws,
  Forall2 wrote_row D ws -> increasing D ->
  emitted_pairs ws = enc_terms (subtract_rows D []).
Proof.
  intros * Writes Sort. rewrite <- (negated_terms_exact _ Sort). clear Sort.
  unfold emitted_pairs. induction Writes as [|[k v] w D ws Row Tail IH];[reflexivity|].
  destruct Row as (_ & _ & _ & Pair & Drop).
  cbn [filter negated_terms]. rewrite Drop. cbn [snd].
  destruct (v =? 0);[exact IH|]. cbn [negb map].
  change (updated_pair w :: map updated_pair (filter (fun w => negb (calls_erase w)) ws) =
    (VInt (KU 32) (Z.of_nat k),VInt (KI 128) (-v)) :: enc_terms (negated_terms D)).
  f_equal;[exact Pair|exact IH].
Qed.

Theorem replay_coefficients : forall s p q dst tls r t place n pc x y D
    answer limit fuel visits e,
  input_rep s p q dst tls n r place t pc x y -> rows t = enc_terms D ->
  inserts_zero answer -> framed_replies place t answer ->
  (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s p q dst n r) =
    Some (visits,ConstantStop e) ->
  Forall2 wrote_row D (machine_writes tls answer limit fuel (caller_frame s p q dst n r)).
Proof.
  intros * (Entry & _ & _ & _ & _ & Pairs) Rows Fresh Frame Bound Run.
  destruct (subtraction_complete_visit _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Frame Bound Run)
    as (Empty & Order & _).
  destruct (replay_writes _ _ _ _ _ _ _ _ _ Frame Run) as [Sites Path].
  rewrite Order in Sites. rewrite Rows in Pairs.
  destruct Path as [[_ Nil]|(u & st & m & ret & Start & Cursor & Path & Final)].
  - rewrite Nil in Sites |- *. rewrite Sites in Pairs. destruct D;[constructor|discriminate].
  - destruct Entry as (Args & M & R & G & _ & Links & Clear).
    apply pending_table_exact in Start as [Start _]. apply replay_dispatch_exact in Start.
    pose proof (dispatch_tree_frame _ _ _ _ _ _ _ _ _ _ _ Args M R G Empty Start Clear) as Keep.
    eapply path_coefficients;[exact Fresh|exact Frame|exact Path| | |].
    + exact (links_frame _ _ _ _ _ Links Keep).
    + rewrite <- Sites. apply incl_refl.
    + rewrite <- Sites,(preserved_pairs _ _ _ _ _ Links Keep (incl_refl _)). exact Pairs.
Qed.

(* No final memory image, table reader, event log or result comparison
   is needed to recover the sequence of nonzero instruction results. *)
Local Opaque replay_subtraction machine_writes checked_services.

Theorem machine_difference : forall s p q dst tls r t place n pc x y D
    keys bs offer visits e,
  input_rep s p q dst tls n r place t pc x y -> rows t = enc_terms D ->
  increasing D ->
  let services := screened s q keys (checked_regions bs offer) in
  machine_at s p q dst tls r services t place n = Some (visits,ConstantStop e) ->
  let ws := recorded_rows s p q dst tls r services t place n in
  Forall2 wrote_row D ws /\ emitted_pairs ws = enc_terms (subtract_rows D []).
Proof.
  intros * Input Rows Sorted services Run ws.
  assert (Writes : Forall2 wrote_row D ws).
  { unfold ws,recorded_rows. unfold machine_at,guarded_subtraction in Run.
    exact (replay_coefficients s p q dst tls r t place n pc x y D
      (checked_services place t services) (cursor_bound t 3) (length (rows t)) visits e Input Rows
      (screened_inserts s q keys place t (protect_offers (reserved_words bs) offer))
      (checked_services_framed place t services) (le_n _) Run). }
  exact (conj Writes (written_difference _ _ Writes Sorted)).
Qed.
