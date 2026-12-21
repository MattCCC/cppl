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
From CppL Require Import NativeKernelOutputPartialMachine NativeKernelFaultPersistence NativeKernelWalkOutput NativeKernelByteGuard NativeKernelWalkProtected NativeKernelByteCoverage.
From CppL Require Import NativeKernelLinear.
Import ListNotations.
Local Open Scope Z_scope.

Lemma paired_prefix : forall place t answer initial ws D tail,
  framed_replies place t answer -> inserts_zero answer ->
  Forall (earlier_write answer initial) ws ->
  map (read_pair_at initial) (map read_site ws ++ tail) = enc_terms D ->
  Forall2 wrote_row (firstn (length ws) D) ws /\
  map (read_pair_at initial) tail = enc_terms (skipn (length ws) D).
Proof.
  intros * Frame Fresh Earlier. revert D.
  induction Earlier as [|w ws Head Rest IH];intros D Pairs.
  - split;[constructor|exact Pairs].
  - destruct D as [|[k v] D];[discriminate|].
    cbn [map app enc_terms] in Pairs. injection Pairs as Key Val More.
    destruct (IH _ More) as [Rows Tail].
    split;[|exact Tail]. constructor;[|exact Rows].
    destruct Head as (m & r & n & next & Step & Pair).
    refine (fresh_write _ _ _ _ _ _ _ _ Fresh _ Step _).
    + destruct Step as (_ & Reply & _).
      exact (proj1 (proj2 (proj2 (proj2 (Frame _ _ Reply))))).
    + rewrite Pair. unfold read_pair_at. now rewrite Key,Val.
Qed.

Definition interrupted_rows answer D (visits : list Z) stop (ws : list row_write) :=
  let done := length ws in
  (exists initial, Forall (earlier_write answer initial) ws) /\
  length visits = S done /\
  Forall2 wrote_row (firstn done D) ws /\
  emitted_pairs ws = enc_terms (subtract_rows (firstn done D) []) /\
  exists k v (m r : bank),
    nth_error D done = Some (k,v) /\
    visits = map read_site ws ++ [r 15] /\
    read_pair_at m (r 15) = (VInt (KU 32) (Z.of_nat k), VInt (KI 128) v) /\
    halted_at answer m r stop.

Theorem partial_difference : forall place t answer initial D visits stop ws,
  framed_replies place t answer -> inserts_zero answer -> increasing D ->
  map (read_pair_at initial) (tree_order place t) = enc_terms D ->
  ordered_prefix visits (tree_order place t) ->
  partial_rows answer initial visits stop ws ->
  interrupted_rows answer D visits stop ws.
Proof.
  intros * Frame Fresh Sorted Pairs [rest Order] (Earlier & m & r & Seen & Pair & Halt).
  rewrite Seen in Order. rewrite Order,<- app_assoc in Pairs.
  destruct (paired_prefix _ _ _ _ _ _ _ Frame Fresh Earlier Pairs) as [Rows Tail].
  split;[now exists initial|].
  split;[rewrite Seen,length_app,length_map;cbn [length];lia|].
  split;[exact Rows|]. split.
  - exact (written_difference _ _ Rows (ordered_donor_prefix _ _ Sorted)).
  - destruct (skipn (length ws) D) as [|[k v] more] eqn:Skip;[discriminate|].
    exists k,v,m,r. split.
    + rewrite <- (Nat.add_0_r (length ws)) at 1.
      rewrite <- nth_error_skipn,Skip. reflexivity.
    + split;[exact Seen|]. split;[|exact Halt]. rewrite Pair.
      cbn [app map enc_terms] in Tail. injection Tail as Key Val _.
      unfold read_pair_at. now rewrite Key,Val.
Qed.

Local Opaque replay_subtraction machine_writes checked_services.

Theorem interrupted_difference : forall s p q dst tls r t place n pc x y D
    keys bs offer visits stop,
  input_rep s p q dst tls n r place t pc x y -> rows t = enc_terms D ->
  increasing D ->
  let services := screened s q keys (checked_regions bs offer) in
  machine_at s p q dst tls r services t place n = Some (visits,interrupted_machine stop) ->
  interrupted_rows (checked_services place t services) D visits stop
    (recorded_rows s p q dst tls r services t place n).
Proof.
  intros * Input Rows Sorted services Run. unfold machine_at,guarded_subtraction in Run.
  pose proof (checked_services_framed place t services) as Frame.
  pose proof (screened_inserts s q keys place t (protect_offers (reserved_words bs) offer)) as Fresh.
  destruct (partial_machine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input Fresh Frame (le_n _) Run)
    as [Prefix [_ Partial]].
  destruct Input as (_ & _ & _ & _ & _ & Pairs). rewrite Rows in Pairs.
  exact (partial_difference _ _ _ _ _ _ _ _ Frame Fresh Sorted Pairs Prefix Partial).
Qed.
