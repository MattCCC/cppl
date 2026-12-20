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
Import ListNotations.
Local Open Scope Z_scope.

(* When a service fails its check the machine stops at that call. *)
Definition guarded_subtraction tls place t offers limit entry :=
  replay_subtraction tls (checked_services place t offers) limit (length (rows t)) entry.

Local Opaque replay_subtraction checked_services replay_row caller_frame.
Theorem guarded_total : forall s x y dst tls m r place t offer limit,
  entry_tree s x y dst tls m r place t -> (cursor_bound t 3 <= limit)%nat ->
  exists visits last,
    guarded_subtraction tls place t offer limit (caller_frame s x y dst m r) = Some (visits,last) /\
    subtraction_summary (checked_services place t offer) m s x place t visits last.
Proof.
  intros * Input Bound. pose proof (checked_services_framed place t offer) as F.
  destruct (subtraction_total _ _ _ _ _ _ _ _ _ _ _ Input F Bound) as (vs & last & Run).
  exists vs, last. exact (conj Run (subtraction_classified _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input F Bound Run)).
Qed.

Theorem guarded_service_stop : forall s x y dst tls m r place t offer limit visits req,
  entry_tree s x y dst tls m r place t -> (cursor_bound t 3 <= limit)%nat ->
  guarded_subtraction tls place t offer limit (caller_frame s x y dst m r) =
    Some (visits,PendingService req) ->
  (offer req = None \/ exists obs, offer req = Some obs /\ ~return_frame place t req (returned obs)) /\
  request_regs req 7 = s /\ exists prefix, visits = prefix ++ [requested_node req].
Proof.
  intros * Input Bound Run. unfold guarded_subtraction in Run.
  pose proof (subtraction_classified s x y dst tls m r place t _ limit _ visits (PendingService req)
    Input (checked_services_framed place t offer) Bound Run) as H.
  pose proof (proj2 (proj2 (proj2 H))) as W.
  exact (conj (proj1 (rejected_service place t offer req) (proj1 W)) (proj2 W)).
Qed.

Theorem guarded_overflow : forall s x y dst tls m r place t offer limit visits pc z,
  entry_tree s x y dst tls m r place t -> (cursor_bound t 3 <= limit)%nat ->
  guarded_subtraction tls place t offer limit (caller_frame s x y dst m r) =
    Some (visits,CoefficientStop pc z) ->
  pc = 442 /\ exists req obs prefix, callee req = InsertSymbol /\ offer req = Some obs /\
    return_frame place t req (returned obs) /\ visits = prefix ++ [requested_node req] /\
    replay_row (returned obs) = Some (RowOverflow pc z) /\ ~ fits_i128 (coefficient_delta (returned obs)).
Proof.
  intros * Input Bound Run. unfold guarded_subtraction in Run.
  pose proof (subtraction_classified s x y dst tls m r place t _ limit _ visits (CoefficientStop pc z)
    Input (checked_services_framed place t offer) Bound Run) as H.
  destruct (proj2 (proj2 (proj2 H))) as [Pc (req & u & prefix & C & A & Rest)].
  destruct (proj1 (checked_services_exact _ _ _ _ _) A) as [(obs & O & E) F]. subst u.
  split;[exact Pc|]. exists req, obs, prefix. exact (conj C (conj O (conj F Rest))).
Qed.

Theorem guarded_completion : forall s x y dst tls m r place t offer limit visits e M,
  entry_tree s x y dst tls m r place t -> (cursor_bound t 3 <= limit)%nat ->
  guarded_subtraction tls place t offer limit (caller_frame s x y dst m r) =
    Some (visits,ConstantStop e) ->
  nodes_in M None t ->
  m x = 0 /\ length visits = length (rows t) /\ NoDup visits /\
    forall i row, nth_error (rows t) i = Some row ->
      exists a, nth_error visits i = Some (place a) /\ nth_error (cells t) i = Some a /\
        fetch M (member (at_cell a) s_row) = Some (VPair (fst row) (snd row)).
Proof.
  intros * Input Bound Run T. unfold guarded_subtraction in Run.
  pose proof (checked_services_framed place t offer) as F.
  destruct (subtraction_complete_visit _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input F Bound Run)
    as [X [_ [L D]]]. split;[exact X|]. split;[exact L|]. split;[exact D|].
  intros * Row. exact (subtraction_source_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input F Bound Run T Row).
Qed.
