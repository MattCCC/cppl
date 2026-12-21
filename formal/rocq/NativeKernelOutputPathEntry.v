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
From CppL Require Import NativeKernelTableTerminals NativeKernelWalkExternal NativeKernelWalkOutside NativeKernelWalkOutput.
From CppL Require Import NativeKernelWalkFresh NativeKernelWalkFreshStep NativeKernelWalkFirstBad NativeKernelWalkThrough.
From CppL Require Import NativeKernelWalkCheckedRows NativeKernelLinear NativeKernelSubtractDiagnostic NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelRowFault NativeKernelFaultPersistence NativeKernelFirstFault NativeKernelFaultDecision.
From CppL Require Import LinearCanonical.
From CppL Require Import NativeKernelWalkDiagnosis NativeKernelPredictDiagnostic.
From CppL Require Import NativeKernelWalkDecision NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelMemoryEntry NativeKernelExpressionRead NativeKernelExpressionExit NativeKernelSourceDiagnosis NativeKernelScannedSubtraction.
From CppL Require Import NativeExecution NativeKernelInterface NativeKernelLogic.
From CppL Require Import NativeKernelContainerOffsets NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelBufferPointers.
From CppL Require Import NativeKernelBufferIndex NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader NativeKernelBufferResident NativeKernelBufferAccess.
From CppL Require Import NativeKernelFrameBufferShared NativeKernelBufferMapped NativeKernelBufferLedger NativeKernelFrameBufferContext.
From CppL Require Import NativeKernelChecker NativeKernelBufferStacks NativeKernelBufferCeiling NativeKernelNodeSearch.
From CppL Require Import NativeKernelNodeCapacity NativeKernelBufferStackRoom NativeKernelBufferStackAccess NativeKernelBufferProjection.
From CppL Require Import NativeKernelBufferStackFrame NativeKernelTableCaptured NativeKernelContainerMemory.
From CppL Require Import NativeKernelWalkHeaderFrame NativeKernelWalkExternal NativeKernelWalkOutside NativeKernelWalkOutput NativeKernelTableTerminals.
From CppL Require Import NativeKernelContainerExit NativeKernelContainerBoot.
From CppL Require Import NativeKernelWalkAttempts NativeKernelContainerProbe.
From CppL Require Import NativeKernelContainerAgreement NativeKernelByteCoverage NativeKernelByteInstall NativeKernelByteGuard NativeKernelBytePause NativeKernelByteStops NativeKernelContainerBytes.
From CppL Require Import NativeKernelByteAgreement NativeKernelContainerCapacity NativeKernelBackingBytes.
From CppL Require Import NativeKernelByteProbe NativeKernelOutputFacts NativeKernelOutputResult NativeKernelOutputZeros.
From CppL Require Import NativeKernelOutputDelivery.
From CppL Require Import NativeKernelOutputReturn.
From CppL Require Import NativeKernelOutputScope NativeKernelOutputPool NativeKernelOutputActions NativeKernelOutputTransient.
From CppL Require Import NativeKernelOutputScan NativeKernelOutputWriteCheck NativeKernelOutputWriteLog NativeKernelOutputWritePath NativeKernelOutputWrites NativeKernelOutputMachineWrites NativeKernelAllocationLog NativeKernelAllocationState NativeKernelWalkOffers.
From CppL Require Import NativeKernelOutputPlacedStores NativeKernelOutputCoefficients NativeKernelOutputDifference NativeKernelWalkProtected NativeKernelWalkDecision NativeKernelWalkCheckedRows NativeKernelWalkFresh.
From CppL Require Import NativeKernelOutputCutInventory NativeKernelOutputPartialDifference NativeKernelOutputInterruption NativeKernelOutputExpression NativeKernelOutputPendingGrant NativeKernelOutputPendingBytes.
From CppL Require Import NativeKernelOutputValues NativeKernelOutputPaths.
From CppL Require Import NativeKernelOutputWriteSafety NativeKernelOutputPartialRows.
From CppL Require Import NativeKernelOutputWriteLayout.
From CppL Require Import NativeKernelOutputClock.
From CppL Require Import NativeKernelDiagnosticStack.
Import ListNotations.
Local Open Scope Z_scope.

(* The only machine input requirements are executable checks on
   the ABI, the caller image and the startup request. *)
Theorem scanned_paths : forall E low under image V left right x D y
    s prior p q dst M a raw pc t place n thread registers keys bs offer,
  output_space E [] [] = true ->
  scan_operands E low under image V left right = Some (([],x),(D,y)) ->
  boot E s prior p q dst M a D (as_words raw) pc x y = Started t place n ->
  let tls := as_words thread in
  let r := register_file registers in
  let used := map (node_at E) (tree_order place t) ++ caller_reserve s prior p q in
  nodes_in M None t /\ rows t = enc_terms D /\
  all_stops E s p q dst tls r t place n pc x y D keys bs offer used.
Proof.
  intros * Abi Scan Start tls r used.
  destruct (started_values E low under image V left right x D y s prior p q dst M a raw pc
    t place n thread registers
    keys bs offer Abi Scan Start) as [Nodes [Rows Values]].
  split;[exact Nodes|]. split;[exact Rows|].
  apply output_space_exact in Abi as [Abi _]. apply node_abi_match in Abi.
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan) as [_ [(_ & Fit & Sorted & _) _]].
  destruct (started_rep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tls r Abi Fit Sorted
    (valid_words raw) (valid_registers registers) (valid_words thread 40) Start) as [Input _].
  eapply paths_from_entry;[exact Input|exact Rows|exact Sorted| |exact Values].
  unfold used. apply in_or_app. right. now left.
Qed.

(* Screen only insert returns. A rejected observation is an unanswered
   request, never evidence of a throw or of successful unwinding. *)
Definition address_guard E used (offer : offers) : offers :=
  fun req =>
    match callee req, offer req with
    | InsertSymbol, Some obs =>
        if room_for E used (regs (returned obs) 0) then Some obs else None
    | _, result => result
    end.

Definition addressed E used (answer : replies) :=
  forall m r u, answer (insert_request m r) = Some u ->
    room_for E used (regs u 0) = true.

Definition address_ok E used req u :=
  match callee req with
  | InsertSymbol => room_for E used (regs u 0) = true
  | RemoveSymbol => True
  end.

Definition exact_addresses E used s q keys bs offer place t :=
  let answer := fun o => checked_services place t (screened s q keys (checked_regions bs o)) in
  forall req u, answer (address_guard E used offer) req = Some u <->
    answer offer req = Some u /\ address_ok E used req u.

Lemma guard_exact : forall E used s q keys bs offer place t,
  exact_addresses E used s q keys bs offer place t.
Proof.
  intros * req u.
  unfold screened,checked_regions,checked_services,fresh_offers,protect_offers,
    address_guard,address_ok.
  destruct (callee req);[|tauto].
  destruct (offer req) as [obs|];[|intuition discriminate].
  destruct (room_for E used (regs (returned obs) 0)) eqn:Room;
    repeat match goal with
    | |- context [if ?test then _ else _] => destruct test
    end; intuition congruence.
Qed.

Lemma addressed_write : forall E used answer m r w n next,
  table_abi E -> In null_block used -> addressed E used answer ->
  completed_write answer m r w n next -> safe_store used w.
Proof.
  intros * Abi Null Guard Step.
  exact (store_bytes _ _ _ _ _ _ _ _ Abi Null (Guard _ _ _ (proj1 (proj2 Step))) Step).
Qed.

(* A successful boot installs exactly the allocation chosen by place_nodes.
   The caller check alone does not include these additional live blocks. *)
Lemma boot_space : forall E s im p q dst M a D pc x y t place n,
  rows_fit D -> increasing D -> accepted_layout E s im p q dst = true ->
  boot E s (with_stacks im dst) p q dst M a D (stack_words im) pc x y = Started t place n ->
  output_space E (live_during E s p q dst im place t) [] = true.
Proof.
  intros * Fit Sorted Layout Start.
  apply layout_accepted in Layout as [Record Dis].
  apply boot_start in Start as (_ & _ & Read & Input).
  destruct (read_ready _ _ _ _ Fit Sorted Read) as [[Unique _] _].
  unfold table_input,table_caller,bind_table in Input.
  destruct (table_space _ _ _ _) as [ps|] eqn:Space;[|discriminate].
  injection Input as <- <-.
  destruct (place_nodes_sound _ _ _ _ Space) as [Count Alloc].
  assert (Names : tree_order (layout_for t ps) t = ps) by (apply address_list;assumption).
  pose proof (proj1 (layout_placement _ _ _ Dis) Alloc) as [Live _].
  apply output_space_exact. unfold live_during. rewrite Names.
  split;[exact Record|]. split;[exact Live|]. split;[exact Live|constructor].
Qed.

Definition ownership_exact E used D ws :=
  forall log id saved, audit_events log = Some (Arena id saved) ->
    (write_room E (map snd saved) ws = true <-> placed_writes E used log id saved D ws).

Lemma addressed_ownership : forall E used D ws answer,
  output_space E used [] = true -> addressed E used answer ->
  Forall2 wrote_row D ws ->
  (forall w, In w ws -> exists m r n next, completed_write answer m r w n next) ->
  ownership_exact E used D ws.
Proof.
  intros * Space Guard Rows Writes log id saved Start. split.
  - intro Room. apply (place_writes _ _ _ _ _ _ _ Start Rows).
    unfold layout_check. rewrite Space,Room. cbn [andb].
    unfold fits_caller. apply forallb_forall. intros w Member.
    destruct (Writes _ Member) as (m & r & n & next & Step).
    exact (Guard _ _ _ (proj1 (proj2 Step))).
  - intros (_ & Scope & _). rewrite (write_scope E _ _ _ ws Start) in Scope.
    destruct (write_room _ _ _);[reflexivity|discriminate].
Qed.

Definition pending_room E h site :=
  match site with
  | None => true
  | Some p => room_between (node_at E p) (inventory h)
  end.

Definition recovery_exact E used ws site :=
  forall log id saved, audit_events log = Some (Arena id saved) ->
    (write_room E (map snd saved) ws &&
      pending_room E (after_writes E id saved ws) site = true <->
     cut_inventory E used log id saved ws site).

Lemma addressed_recovery : forall E used D ws site,
  ownership_exact E used D ws -> pending_fits E used site = true ->
  recovery_exact E used ws site.
Proof.
  intros * Own Fit log id saved Start. split.
  - intros [Room Open]%andb_true_iff.
    apply (restore_cut _ _ _ _ _ _ _ _ (proj1 (Own _ _ _ Start) Room)).
    destruct site as [p|];[exact (proj2 (andb_true_iff _ _) (conj Fit Open))|reflexivity].
  - intros [[[_ [Run _]] _] _].
    rewrite replay_append,write_replay in Run.
    destruct (write_room E (map snd saved) ws);[|discriminate].
    destruct site as [p|];[|reflexivity].
    cbn [open_events replay_events arena_step] in Run. rewrite Nat.eqb_refl in Run.
    cbn [andb] in Run. cbn [andb pending_room].
    destruct (room_between _ _);[reflexivity|discriminate].
Qed.

Definition stopped_bytes E used D answer visits stop ws :=
  ownership_exact E used (firstn (length ws) D) ws /\
  Forall (safe_store used) ws /\
  exists m (r : bank), visits = map read_site ws ++ [r 15] /\
    halted_at answer m r stop /\ final_update used answer m r stop /\
    recovery_exact E used ws (pending_site answer m r).

Lemma addressed_cut : forall E used answer D visits stop ws,
  output_space E used [] = true ->
  table_abi E -> In null_block used -> addressed E used answer -> inserts_zero answer ->
  interrupted_rows answer D visits stop ws -> stopped_bytes E used D answer visits stop ws.
Proof.
  intros * Space Abi Null Guard Fresh ([initial Earlier] & _ & Rows & _ & k & v & m & r &
    _ & Sites & _ & Halt).
  assert (Own : ownership_exact E used (firstn (length ws) D) ws).
  { apply (addressed_ownership _ _ _ _ _ Space Guard Rows). intros w Member.
    destruct (proj1 (Forall_forall _ _) Earlier _ Member) as (before & regs & n & next & Step & _).
    now exists before,regs,n,next. }
  split;[exact Own|]. split.
  - apply Forall_forall. intros w Member.
    destruct (proj1 (Forall_forall _ _) Earlier _ Member) as (before & regs & n & next & Step & _).
    exact (addressed_write _ _ _ _ _ _ _ _ Abi Null Guard Step).
  - exists m,r. split;[exact Sites|]. split;[exact Halt|].
    assert (Fit : pending_fits E used (pending_site answer m r) = true).
    { unfold pending_site. destruct (answer (insert_request m r)) as [u|] eqn:Reply.
      - exact (Guard _ _ _ Reply).
      - reflexivity. }
    split;[exact (last_update_bytes _ _ _ _ _ _ Abi Null Fresh Halt Fit)|].
    exact (addressed_recovery _ _ _ _ _ Own Fit).
Qed.

Definition store_bounds E used D answer visits last ws :=
  match last with
  | AwaitClone _ _ => False
  | PendingService req => stopped_bytes E used D answer visits (MissingService req) ws
  | CoefficientStop ip u => stopped_bytes E used D answer visits (OverflowEdge ip u) ws
  | ConstantStop _ => ownership_exact E used D ws /\ Forall (safe_store used) ws
  end.

Local Opaque machine_at recorded_rows checked_services.

Lemma guarded_stores : forall E used s p q dst tls r t place n pc x y D keys bs offer visits last,
  output_space E used [] = true ->
  table_abi E -> In null_block used ->
  input_rep s p q dst tls n r place t pc x y -> rows t = enc_terms D ->
  increasing D -> row_decision D x y visits last ->
  let services := screened s q keys (checked_regions bs offer) in
  addressed E used (checked_services place t services) ->
  machine_at s p q dst tls r services t place n = Some (visits,last) ->
  store_bounds E used D (checked_services place t services) visits last
    (recorded_rows s p q dst tls r services t place n).
Proof.
  intros * Space Abi Null Input Rows Sort Decision services Guard Run.
  pose proof (screened_inserts s q keys place t (protect_offers (reserved_words bs) offer)) as Fresh.
  destruct last as [ip c|req|ip u|e].
  - exact Decision.
  - exact (addressed_cut _ _ _ _ _ _ _ Space Abi Null Guard Fresh
      (interrupted_difference _ _ _ _ _ _ _ _ _ _ _ _ _ keys bs offer visits
        (MissingService req) Input Rows Sort Run)).
  - exact (addressed_cut _ _ _ _ _ _ _ Space Abi Null Guard Fresh
      (interrupted_difference _ _ _ _ _ _ _ _ _ _ _ _ _ keys bs offer visits
        (OverflowEdge ip u) Input Rows Sort Run)).
  - destruct (machine_stores _ _ _ _ _ _ _ _ _ _ _ _ Run) as [_ Path].
    destruct (machine_difference _ _ _ _ _ _ _ _ _ _ _ _ _ keys bs offer _ _
      Input Rows Sort Run) as [Pairs _].
    fold services in Pairs.
    split.
    { apply (addressed_ownership _ _ _ _ _ Space Guard Pairs).
      destruct Path as [[_ ->]|(u & st & m & regs & _ & _ & Writes & _)].
      - intros w Member. contradiction.
      - exact (path_writes _ _ _ _ _ _ _ Writes). }
    destruct Path as [[_ ->]|(u & st & m & regs & _ & _ & Writes & _)];
      [constructor|].
    apply Forall_forall. intros w Member.
    destruct (path_writes _ _ _ _ _ _ _ Writes _ Member) as (before & reg & a & next & Step).
    exact (addressed_write _ _ _ _ _ _ _ _ Abi Null Guard Step).
Qed.

Definition clock_agreement E V left right D x y last ws dst :=
  clock_replay E V left right D x y last /\
  forall ip out target final, last = ConstantStop (StoredExit ip out (Back target final)) ->
    forall clock os t u answer, (first_fresh_clock V <= clock)%nat ->
      attempts E left right (State V clock) os t -> In (Returned u answer) os ->
      answer = expression_success (expression_at_writes ws out dst).

Definition observed_probe E M G H cl ca :=
  forall low under image V left right x D y
    h g prior raw s p q dst N a pc thread registers offer im t place n,
    scan_operands E low under image V left right = Some (([],x),(D,y)) ->
    let bs := allocations image ++ prior in
    stack_site h g bs = true ->
    project_stacks E M G H cl ca h g bs (as_words raw) = Some im ->
    accepted_layout E s im p q dst = true ->
    boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y = Started t place n ->
    let tls := as_words thread in
    let r := register_file registers in
    let keys := both_keys h g in
    let blocks := stack_blocks im in
    let used := live_during E s p q dst im place t in
    all_stops E s p q dst tls r t place n pc x y D keys blocks offer used /\
    exists visits last,
      returned_values E low under image V left right D x y s p q dst tls r t place n
        keys blocks offer visits last /\
      preserved_at_stop (backing_blocks E cl ca bs im) (as_words raw) last /\
      diagnostic_path E s last /\
      clock_agreement E V left right D x y last
        (recorded_rows s p q dst tls r (screened s q keys (checked_regions blocks offer))
          t place n) dst /\
      exact_addresses E used s q keys blocks offer place t /\
      (let services := screened s q keys (checked_regions blocks offer) in
        addressed E used (checked_services place t services) ->
        store_bounds E used D (checked_services place t services) visits last
          (recorded_rows s p q dst tls r services t place n)).

Local Opaque machine_at.

Lemma observed_from_bytes : forall E M G H cl ca,
  byte_probe E M G H cl ca -> observed_probe E M G H cl ca.
Proof.
  intros * [_ Probe] low under image V left right x D y h g prior raw s p q dst N a pc
    thread registers offer im t place n Scan bs Site Built Layout Start tls r keys blocks used.
  destruct (Probe low under image V left right x D y h g prior (as_words raw) s p q dst N a pc tls r
    offer im t place n Scan
    (valid_words raw) (valid_registers registers) (valid_words thread 40) Site Built Layout Start)
    as [Replay Safe].
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan) as [_ [(_ & Fit & Sort & _) _]].
  destruct (region_values E M G H cl ca h g bs im s p q dst N D pc x y tls r offer
    low under image V left right t place n Sort Replay)
    as (visits & last & Values).
  pose proof (proj1 Values) as Run.
  destruct Replay as ((_ & _ & _ & Input & _) & _ & Rows & _).
  assert (Null : In null_block used) by (unfold used,live_during;apply in_or_app;right;now left).
  pose proof (replay_values_sound E s used p q dst tls r t place n pc x y D keys blocks
    offer visits last Input Rows Fit Sort Null Run) as Trace.
  split.
  - exact (paths_from_entry E s p q dst tls r t place n pc x y D keys blocks offer used
      Input Rows Sort Null Trace).
  - exists visits,last. split;[exact Values|]. split;[exact (Safe _ _ Run)|].
    split;[exact (machine_diagnostic E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input Run)|].
    destruct Trace as (vs & endpt & Other & _ & _ & Decision & _).
    unfold keys,blocks in Other. rewrite Run in Other. injection Other as <- <-.
    split.
    { pose proof (replay_from_clock _ _ _ _ _ _ _ _ _ _ _ _ Decision Scan) as Replay.
      split;[exact Replay|].
      intros ip out target final Exit clock os t' u answer Bound Attempts Member.
      pose proof (proj1 (proj2 (proj2 (proj2 (Replay clock) Bound)) os t' Attempts)) as All.
      pose proof (proj1 (Forall_forall _ _) All _ Member) as Match.
      destruct (proj2 (proj2 Values) ip out target final Exit) as [Value _].
      unfold keys,blocks. rewrite Value. subst last. exact (proj2 Match). }
    split;[apply guard_exact|]. intros services Guard.
    pose proof (boot_space _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fit Sort Layout Start) as Space.
    apply layout_accepted in Layout as [Abi _]. apply node_abi_match in Abi.
    exact (guarded_stores E used s p q dst tls r t place n pc x y D keys blocks offer
      visits last Space Abi Null Input Rows Sort Decision Guard Run).
Qed.

(* Retain the original execution, including observations with bad addresses.
   The guarded execution can stop earlier and has its own visits and exit. *)
Definition path_probe E M G H cl ca :=
  observed_probe E M G H cl ca /\
  forall low under image V left right x D y
    h g prior raw s p q dst N a pc thread registers offer im t place n,
    scan_operands E low under image V left right = Some (([],x),(D,y)) ->
    let bs := allocations image ++ prior in
    stack_site h g bs = true ->
    project_stacks E M G H cl ca h g bs (as_words raw) = Some im ->
    accepted_layout E s im p q dst = true ->
    boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y = Started t place n ->
    let tls := as_words thread in
    let r := register_file registers in
    let keys := both_keys h g in
    let blocks := stack_blocks im in
    let used := live_during E s p q dst im place t in
    let guarded := address_guard E used offer in
    let services := screened s q keys (checked_regions blocks guarded) in
    exists visits last,
      returned_values E low under image V left right D x y s p q dst tls r t place n
        keys blocks guarded visits last /\
      preserved_at_stop (backing_blocks E cl ca bs im) (as_words raw) last /\
      diagnostic_path E s last /\
      clock_agreement E V left right D x y last
        (recorded_rows s p q dst tls r services t place n) dst /\
      store_bounds E used D (checked_services place t services) visits last
        (recorded_rows s p q dst tls r services t place n).

Theorem paths_from_bytes : forall E M G H cl ca,
  byte_probe E M G H cl ca -> path_probe E M G H cl ca.
Proof.
  intros * Bytes. pose proof (observed_from_bytes _ _ _ _ _ _ Bytes) as Observed.
  split;[exact Observed|].
  intros low under image V left right x D y h g prior raw s p q dst N a pc
    thread registers offer im t place n Scan bs Site Built Layout Start
    tls r keys blocks used guarded services.
  destruct (Observed low under image V left right x D y h g prior raw s p q dst N a pc
    thread registers guarded im t place n Scan Site Built Layout Start)
    as [_ (visits & last & Values & Safe & Diagnostic & Clock & _ & Bounds)].
  exists visits,last. split;[exact Values|]. split;[exact Safe|].
  split;[exact Diagnostic|].
  split;[exact Clock|].
  apply Bounds. intros m regs u Reply.
  exact (proj2 (proj1 (guard_exact E used s q keys blocks offer place t
    (insert_request m regs) u) Reply)).
Qed.

From CppL Require Import NativeExecution.
Local Open Scope nat_scope.

(* Instantiate the guarded trace at the caller's actual return state.
   The machine supplies the decision, including for interrupted traces. *)
Definition resumed_probe E M G H cl ca exit :=
  let V := memory exit in
  forall low under image left right x D y
    h g prior raw s p q dst N a pc thread registers offer im t place n,
    scan_operands E low under image V left right = Some (([],x),(D,y)) ->
    let bs := allocations image ++ prior in
    stack_site h g bs = true ->
    project_stacks E M G H cl ca h g bs (as_words raw) = Some im ->
    accepted_layout E s im p q dst = true ->
    boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y = Started t place n ->
    let tls := as_words thread in
    let r := register_file registers in
    let keys := both_keys h g in
    let blocks := stack_blocks im in
    let used := live_during E s p q dst im place t in
    let guarded := address_guard E used offer in
    let services := screened s q keys (checked_regions blocks guarded) in
    exists visits last,
      returned_values E low under image V left right D x y s p q dst tls r t place n
        keys blocks guarded visits last /\
      preserved_at_stop (backing_blocks E cl ca bs im) (as_words raw) last /\
      diagnostic_path E s last /\
      clock_agreement E V left right D x y last
        (recorded_rows s p q dst tls r services t place n) dst /\
      store_bounds E used D (checked_services place t services) visits last
        (recorded_rows s p q dst tls r services t place n) /\
      (forall count, exists os u, attempts E left right exit os u /\ length os = count) /\
      forall os u, attempts E left right exit os u ->
        Forall (source_matches E D x y last) os /\ memory u = V /\ next exit <= next u /\
        forall ip out target final, last = ConstantStop (StoredExit ip out (Back target final)) ->
          forall z answer, In (Returned z answer) os ->
            answer = expression_success
              (expression_at_writes (recorded_rows s p q dst tls r services t place n) out dst).

Lemma resume_probe : forall E M G H cl ca exit,
  first_fresh_clock (memory exit) <= next exit ->
  path_probe E M G H cl ca -> resumed_probe E M G H cl ca exit.
Proof.
  intros E M G H cl ca [V clock] Fresh [_ Probe]. unfold resumed_probe. intros low under image left right x D y
    h g prior raw s p q dst N a pc thread registers offer im t place n Scan Site
    Built Layout Start.
  destruct (Probe low under image V left right x D y h g prior raw s p q dst N a pc
    thread registers offer im t place n Scan Site Built Layout Start)
    as (visits & last & Values & Safe & Diagnostic & Clock & Bounds).
  exists visits,last. split;[exact Values|]. split;[exact Safe|]. split;[exact Diagnostic|].
  split;[exact Clock|]. split;[exact Bounds|].
  destruct Clock as [Replay Equal].
  destruct (proj2 (Replay clock) Fresh) as [_ [Any All]].
  split;[exact Any|]. intros os u Run.
  destruct (All os u Run) as [Match [Same Later]].
  split;[exact Match|]. split;[exact Same|]. split;[exact Later|].
  intros ip out target final End z answer InRun.
  exact (Equal _ _ _ _ End clock os u z answer Fresh Run InRun).
Qed.
