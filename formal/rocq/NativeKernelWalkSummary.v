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
Import ListNotations.
Local Open Scope Z_scope.

Definition subtraction_summary (answer : replies) (m : bank) s x place t visits last :=
  ordered_prefix visits (tree_order place t) /\ NoDup visits /\
  match last with
  | AwaitClone pc _ => m x <> 0 /\ pc = 46 /\ visits = []
  | PendingService req =>
      m x = 0 /\ answer req = None /\ request_regs req 7 = s /\
        exists prefix, visits = prefix ++ [requested_node req]
  | CoefficientStop pc z =>
      m x = 0 /\ pc = 442 /\ exists req u prefix,
      callee req = InsertSymbol /\ answer req = Some u /\
      visits = prefix ++ [requested_node req] /\
      replay_row u = Some (RowOverflow pc z) /\ ~ fits_i128 (coefficient_delta u)
  | ConstantStop _ => m x = 0 /\ visits = tree_order place t
  end.

Local Opaque replay_machine replay_subtraction.

Theorem subtraction_classified : forall s x y dst tls m r place t answer limit fuel visits last,
  entry_tree s x y dst tls m r place t -> framed_replies place t answer ->
  (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s x y dst m r) = Some (visits,last) ->
  subtraction_summary answer m s x place t visits last.
Proof.
  intros * Input Fr Bound Run. pose proof Input as (P & M & R & G & Root & T & Clear).
  destruct (Z.eq_dec (m x) 0) as [X|X].
  - destruct (Z.eq_dec (m y) 0) as [Y|Y].
    + assert (Empty : t = Leaf).
      { destruct t;[reflexivity|]. exfalso. apply (proj2 (linked_nonzero _ _ _ _ T));[discriminate|].
        exact (eq_trans (eq_sym Root) Y). }
      destruct (empty_replay _ _ _ _ _ _ _ P M R G X Y) as [e [Hit _]].
      rewrite (replay_direct_exit _ _ _ _ _ _ Hit) in Run. injection Run as <- <-.
      subst t. exact (conj (prefix_refl []) (conj (NoDup_nil _) (conj X eq_refl))).
    + assert (N : t <> Leaf) by (intros ->;exact (Y Root)).
      destruct (nonempty_replay _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input Fr X N Bound Run)
        as (u & E & Frame & Ready & Prefix & Distinct & Report).
      split;[exact Prefix|]. split;[exact Distinct|].
      destruct last as [pc c|req|ip v|e].
      * exact (False_rect _ Report).
      * destruct Report as [Missing [Addr Tail]].
        exact (conj X (conj Missing (conj (eq_trans Addr (proj1 (proj2 Ready))) Tail))).
      * exact (conj X Report).
      * exact (conj X (proj1 Report)).
  - destruct (proj2 (clone_pending_iff _ _ _ _ _ _ _ P M R G) X) as [c E].
    rewrite (replay_needs_clone _ _ _ _ _ _ _ E) in Run. injection Run as <- <-.
    split;[exists (tree_order place t);reflexivity|].
    exact (conj (NoDup_nil _) (conj X (conj eq_refl eq_refl))).
Qed.

Theorem subtraction_complete_visit : forall s x y dst tls m r place t answer limit fuel visits e,
  entry_tree s x y dst tls m r place t -> framed_replies place t answer ->
  (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s x y dst m r) = Some (visits,ConstantStop e) ->
  m x = 0 /\ visits = tree_order place t /\ length visits = length (rows t) /\ NoDup visits.
Proof.
  intros * Input Fr Bound Run.
  destruct (subtraction_classified _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input Fr Bound Run)
    as [_ [D [X V]]]. subst visits. exact (conj X (conj eq_refl (conj (order_rows_length _ _) D))).
Qed.

Theorem subtraction_source_rows : forall s x y dst tls m r place t answer limit fuel visits e M i row,
  entry_tree s x y dst tls m r place t -> framed_replies place t answer ->
  (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s x y dst m r) = Some (visits,ConstantStop e) ->
  nodes_in M None t -> nth_error (rows t) i = Some row ->
  exists a, nth_error visits i = Some (place a) /\ nth_error (cells t) i = Some a /\
    fetch M (member (at_cell a) s_row) = Some (VPair (fst row) (snd row)).
Proof.
  intros * Input Fr Bound Run Source Row.
  destruct (subtraction_complete_visit _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input Fr Bound Run)
    as [_ [-> _]].
  destruct Input as (_ & _ & _ & _ & _ & T & _).
  destruct (indexed_row _ _ _ _ _ _ T Source Row) as (a & A & F & _).
  exists a. exact (conj (order_index _ _ _ _ A) (conj A F)).
Qed.
