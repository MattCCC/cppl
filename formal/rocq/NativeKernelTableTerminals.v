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
From CppL Require Import NativeKernelWalkResult NativeKernelTableLoaded.
From CppL Require Import NativeKernelOrderedTableStorage NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking.
From CppL Require Import NativeKernelPhysicalNodes NativeKernelTableRegion NativeKernelTableLayout NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan NativeKernelTableBuild NativeKernelTableLinked.
From CppL Require Import NativeKernelTableDeploy NativeKernelTableBind NativeKernelOrderedTableHistory NativeKernelTableRead.
From CppL Require Import NativeKernelExpressionScan NativeKernelTableCaller NativeKernelImageStorage NativeKernelTableExtract.
From CppL Require Import NativeKernelTablePrepared NativeKernelTableBoot NativeKernelTableStarted.
Import ListNotations.
Local Open Scope Z_scope.


Definition unavailable keys place t offer req :=
  offer req = None \/ exists obs, offer req = Some obs /\
    (~ return_frame place t req (returned obs) \/ ~ preserves_request keys req (returned obs)).

Theorem missing_or_invalid : forall keys place t offer req,
  protected_services keys place t offer req = None <-> unavailable keys place t offer req.
Proof.
  intros *. unfold protected_services. rewrite rejected_service.
  unfold unavailable,protect_offers.
  destruct (offer req) as [obs|] eqn:Pick.
  - destruct (check_protected keys req (returned obs)) eqn:Gate.
    + split.
      * intros [Bad|[v [Eq Bad]]];[discriminate Bad|]. injection Eq as <-.
        right. exists obs. exact (conj eq_refl (or_introl Bad)).
      * intros [Bad|[v [Eq [Bad|Bad]]]];[discriminate Bad| |].
        -- injection Eq as <-. right. exists obs. exact (conj eq_refl Bad).
        -- injection Eq as <-. exact (False_rect _ (Bad (proj1 (protected_exact _ _ _) Gate))).
    + split;[|intros _;left;reflexivity]. intros _. right. exists obs.
      split;[reflexivity|]. right. intros Keep. apply protected_exact in Keep. congruence.
  - split;intros _;left;reflexivity.
Qed.

Definition table_outcome s q dst r pc x y place t offer visits last :=
  let keys := walk_words s q in
  match last with
  | AwaitClone _ _ => False
  | PendingService req =>
      unavailable keys place t offer req /\ request_regs req 7 = s /\
      exists prefix, visits = prefix ++ [requested_node req]
  | CoefficientStop ip z =>
      ip = 442 /\ exists req obs prefix, callee req = InsertSymbol /\
        offer req = Some obs /\ return_frame place t req (returned obs) /\
        preserves_request keys req (returned obs) /\
        visits = prefix ++ [requested_node req] /\
        replay_row (returned obs) = Some (RowOverflow ip z) /\
        ~ fits_i128 (coefficient_delta (returned obs))
  | ConstantStop e => visits = tree_order place t /\ constant_bytes s dst pc r (x-y) e
  end.

Local Opaque replay_machine replay_subtraction guarded_subtraction replay_row.

Lemma summarize_table_exit : forall s p q dst (n r : bank) place t pc x y offer visits last,
  n p = 0 ->
  subtraction_summary (protected_services (walk_words s q) place t offer) n s p place t visits last ->
  (forall e, last = ConstantStop e ->
    visits = tree_order place t /\ constant_bytes s dst pc r (x-y) e) ->
  table_outcome s q dst r pc x y place t offer visits last.
Proof.
  intros * Empty [_ [_ End]] Final. destruct last as [ip c|req|ip z|e].
  - exact (proj1 End Empty).
  - destruct End as [_ [Missing Info]].
    exact (conj (proj1 (missing_or_invalid _ _ _ _ _) Missing) Info).
  - destruct End as (_ & Pc & req & u & prefix & Kind & Hit & History & Row & Overflow).
    apply protected_services_exact in Hit as [Service Kept].
    apply checked_services_exact in Service as [[obs [Given Eq]] Frame]. subst u.
    split;[exact Pc|]. exists req,obs,prefix.
    exact (conj Kind (conj Given (conj Frame (conj Kept (conj History (conj Row Overflow)))))).
  - exact (Final e eq_refl).
Qed.

Theorem table_outcome_exact : forall s p q dst tls n r place t pc x y offer visits last,
  input_rep s p q dst tls n r place t pc x y ->
  machine_at s p q dst tls r (protect_offers (walk_words s q) offer) t place n = Some (visits,last) ->
  ordered_prefix visits (tree_order place t) /\ NoDup visits /\
    table_outcome s q dst r pc x y place t offer visits last.
Proof.
  intros * (Entry & _ & Return & [Empty Left] & Right & _) Run. subst pc x y.
  destruct (guarded_total s p q dst tls n r place t (protect_offers (walk_words s q) offer)
    (cursor_bound t 3) Entry (le_n _)) as (vs & z & Hit & Summary).
  change (machine_at s p q dst tls r (protect_offers (walk_words s q) offer) t place n =
    Some (vs,z)) in Hit.
  rewrite Run in Hit. injection Hit as <- <-.
  split;[exact (proj1 Summary)|]. split;[exact (proj1 (proj2 Summary))|].
  apply (summarize_table_exit s p q dst n r place t _ _ _ offer visits last Empty Summary).
  intros e ->. unfold machine_at in Run. exact (protected_constant_bytes s p q dst tls n r place t offer
    (cursor_bound t 3) visits e Entry Empty (le_n _) Run).
Qed.

Theorem loaded_outcome : forall E low under im M a b N owner s p q dst m pc t place n
  (tls r : bank) offer, table_abi E -> data_words m -> data_words r -> word (tls 40) ->
  load_call E low under im M a b N owner s p q dst m pc = Some (Started t place n) ->
  exists x D y visits last,
    scan_operands E low under im M a b = Some (([],x),(D,y)) /\
    nodes_in N None t /\ rows t = enc_terms D /\
    machine_at s p q dst tls r (protect_offers (walk_words s q) offer) t place n = Some (visits,last) /\
    ordered_prefix visits (tree_order place t) /\ NoDup visits /\
    table_outcome s q dst r pc x y place t offer visits last.
Proof.
  intros * Abi M0 R Guard Load.
  destruct (loaded_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tls r
    (protect_offers (walk_words s q) offer) Abi M0 R Guard Load)
    as (x & D & y & visits & last & Scan & Input & Nodes & Rows & Run & _).
  exists x,D,y,visits,last. split;[exact Scan|]. split;[exact Nodes|]. split;[exact Rows|].
  split;[exact Run|]. exact (table_outcome_exact _ _ _ _ _ _ _ _ _ _ _ _ offer _ _ Input Run).
Qed.
