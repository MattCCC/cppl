From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Certificate Checker Linear KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferCheck NativeKernelEvidence
  NativeKernelPropositions NativeKernelCheckRefinement NativeKernelFrameBufferNested NativeKernelFrameBufferStart
  NativeKernelFrameBufferValidation NativeKernelFrameBufferPrefix NativeKernelRepresentation
  NativeKernelDepth KernelEntry NativeObligations NativeKernelSoundness NativeKernelAcceptance
  NativeKernelFrameBufferPublication NativeKernelFrameBufferPasses NativeKernelFrameBufferReuse NativeKernelFrameBufferSecond
  NativeKernelFrameBufferJoined NativeKernelAllocationAgreement NativeKernelFrameBufferChoice NativeKernelFrameBufferPolicy
  NativeKernelLogic NativeKernelValidation NativeKernelValidationSpace NativeKernelValidationPeak
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace NativeKernelPublicFrames NativeCxxAllocationAgreement
  NativeKernelPublicReuse.
From CppL Require Import NativeKernelBufferPointers NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident NativeKernelBufferAccess NativeKernelBufferMapped NativeKernelBufferLedger.
From CppL Require Import NativeKernelBufferStacks NativeKernelBufferStackAccess NativeKernelBufferProjection NativeKernelStackBacking.
From CppL Require Import NativeKernelStackImage NativeKernelBufferStackRoom.
From CppL Require Import NativeKernelStackRetention NativeKernelStackUnwind NativeKernelPublicCapacity.
From CppL Require Import NativeKernelStackCheckpoint NativeKernelStackReturn.
From CppL Require Import NativeKernelStackNested.
From CppL Require Import NativeKernelStackSecond NativeKernelStackValidation NativeKernelStackReused NativeKernelStackPolicy.
From CppL Require Import NativeKernelStackPublication NativeKernelAllocationReplay NativeKernelUniversalPublication NativeKernelArgumentOwners NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelLivePublication NativeKernelMemoryEntry.
From CppL Require Import NativeCxxRepresentation.
From CppL Require Import NativeKernelStackGuards NativeKernelStackTruth NativeKernelMemoryImage NativeKernelImageStorage NativeKernelObservedInputs NativeKernelPublicStack.
From CppL Require Import NativeKernelStackFamily.
From CppL Require Import NativeKernelLiveEntry NativeKernelPublicHistory NativeKernelImagePublication NativeKernelAllocationTickets.
From CppL Require Import NativeKernelAllocationState NativeKernelAllocationLog NativeKernelAllocationCoverage NativeKernelAllocationImage.
From CppL Require Import NativeKernelAllocationFrame NativeKernelAllocationSnapshot NativeKernelAllocationPublication NativeKernelRecordedCalls.
From CppL Require Import NativeKernelOrderedTableSteps NativeKernelSubtractResources NativeKernelTracePressure NativeKernelGrantOwnership.
From CppL Require Import NativeKernelImageClearance NativeKernelOwnerStorage NativeKernelAllocationRetirement NativeKernelAllocationReconcile.
From CppL Require Import NativeKernelUniqueBase NativeKernelAddressEvent NativeKernelAddressLog NativeKernelDistinctBase.
From CppL Require Import NativeKernelNumberRecovery NativeKernelNumberStream NativeKernelGrantOrdinal NativeKernelGrantPosition.
From CppL Require Import NativeKernelGrantOccurrence NativeKernelAddressReuse NativeKernelOriginList NativeKernelOwnerOrigins.
From CppL Require Import NativeKernelLiveOrigin NativeKernelImageContinuation NativeKernelImagePositions NativeKernelReleaseOrigin.
From CppL Require Import NativeKernelTaggedTrace NativeKernelTagCompleteness NativeKernelLifetimeAudit NativeKernelAuditPositions.
From CppL Require Import NativeKernelAddressImage NativeKernelLifetimeSource NativeKernelRecordedPublication NativeKernelLifetimeImage.
From CppL Require Import NativeKernelOriginProtection NativeKernelLifetimeEntry NativeKernelLifetimePrefixes NativeKernelLifetimeCapture.
From CppL Require Import NativeKernelLifetimeSeries NativeKernelLifetimeSnapshot NativeKernelLifetimePublication NativeKernelOwnerCuts.
From CppL Require Import NativeKernelOwnerCandidates NativeKernelOwnerAmbiguity NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelPublicLocations NativeKernelCaptureCheck NativeKernelCallerResponse NativeKernelCaptureReplay.
From CppL Require Import NativeKernelCaptureDepth NativeKernelSourceJournal NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs NativeKernelBoundaryKeys NativeKernelRootRewrite.
From CppL Require Import NativeKernelLinkedCells NativeKernelFreshExtension NativeKernelCellRestore NativeKernelHistoryBoundary.
From CppL Require Import NativeKernelHistoryInitial NativeKernelStoreBoundary NativeKernelCallerExpiry NativeKernelBorrowWindow.
From CppL Require Import NativeKernelAssignProjection NativeKernelCellDistance NativeKernelCallerExchange NativeKernelRetireDistance.
From CppL Require Import NativeKernelHistoryCost NativeKernelHistoryLower NativeKernelHistoryMinimum NativeKernelHistoryDuration.
From CppL Require Import NativeKernelHistoryLengths NativeKernelCallerSpans NativeKernelSpanTimetable NativeKernelSpanTotal.
From CppL Require Import NativeKernelCaptureSpans NativeKernelSnapshotJournal NativeKernelJournalClock NativeKernelCommonDepth.
From CppL Require Import NativeKernelDepthBisection NativeKernelSeriesThreshold NativeKernelDepthVector NativeKernelSeriesCertificate.
From CppL Require Import NativeKernelDepthVerdict NativeKernelSeriesVerdict.
From CppL Require Import NativeKernelSeriesConvergence.
From CppL Require Import NativeKernelStackEvidenceSeries NativeKernelStackCycle NativeKernelStackSelected.
From CppL Require Import NativeKernelStackOrderTruth NativeKernelContainerPolicy.
From CppL Require Import NativeKernelContainerPublication NativeKernelByteProbe.
From CppL Require Import NativeKernelBytePrefix.
From CppL Require Import NativeKernelBytePublication NativeKernelOutputScan.
From CppL Require Import NativeKernelOutputExpressionProbe.
From CppL Require Import NativeKernelOutputPathEntry NativeKernelOutputExpressionTruth.
From CppL Require Import NativeKernelSourceDispatch NativeSourceOctets.
From CppL Require Import NativeKernelOutputClock NativeKernelExpressionScan
  NativeKernelWalkAttempts NativeKernelScannedSubtraction NativeKernelWalkDecision.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.


Definition path_prefix E ts base state :=
  let P := fun s before =>
    path_probe E (memory s) (scope_after before []) [] (capacity_after before [] base) 0 in
  wp (source_layers E ts (input_slot 4))
    (fun s _ => P s ts)
    (fun s _ => exists before T rest, ts = before ++ T :: rest /\ P s before) state.

Theorem path_prefix_from_bytes : forall E ts base state,
  byte_prefix E ts base state -> path_prefix E ts base state.
Proof.
  intros * Run. unfold byte_prefix in Run. unfold path_prefix.
  eapply wp_mono;[exact Run| |].
  - intros s r Probe. exact (paths_from_bytes _ _ _ _ _ _ Probe).
  - intros s x (before & T & rest & Eq & Probe).
    exists before,T,rest. exact (conj Eq (paths_from_bytes _ _ _ _ _ _ Probe)).
Qed.

(* Base requests and rescheduled requests can use the same result.
   The schedule need not match the recorded run. *)
Definition checked_paths c v both :=
  exists P k ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\
    evidence c = KernelEntry.native_of_evid k /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
    replay_truth c P k /\
    path_prefix (machine c) ts 0 (State (fresh_source P) 5) /\
    (both = true ->
      let cap := binder_peak (native_of_prop P) in
      path_prefix (machine c) ts cap (State (spare_heap cap P) 5)).

Lemma source_paths : forall c v, byte_publication c v -> checked_paths c v true.
Proof.
  intros * (_ & _ & P & k & ts & Q & e & Val & Goal & Ev & Peel & Shape & _ &
    _ & _ & _ & [First Second] & Truth).
  exists P,k,ts,Q,e. split;[exact Val|]. split;[exact Goal|]. split;[exact Ev|].
  split;[exact Peel|]. split;[exact Truth|]. rewrite Shape.
  split;[exact (path_prefix_from_bytes _ _ _ _ First)|].
  intros _. exact (path_prefix_from_bytes _ _ _ _ Second).
Qed.

Lemma selected_paths : forall c v, ordered_bytes c v -> checked_paths c v false.
Proof.
  intros * (P & k & ts & Q & e & Val & Goal & Ev & Peel & _ & _ & _ & _ & _ & First & Truth).
  exists P,k,ts,Q,e. split;[exact Val|]. split;[exact Goal|]. split;[exact Ev|].
  split;[exact Peel|]. split;[exact Truth|].
  split;[exact (path_prefix_from_bytes _ _ _ _ First)|discriminate].
Qed.

Theorem paths_at_publication : forall c t r v both,
  byte_entry c -> publication_at c t r v both -> checked_paths c v both.
Proof.
  intros * (_ & _ & Checked & Public) Event. destruct Event as [d Run V|Run V].
  - exact (source_paths _ _ (proj1 (Public d t r v Run V))).
  - exact (selected_paths _ _ (proj2 (proj2 (proj2 (Checked _ Run) t r v eq_refl V)))).
Qed.

Definition entry_paths c :=
  expression_truth c /\
  forall t r v both, publication_at c t r v both -> checked_paths c v both.

Theorem snapshot_paths : forall xs after final x,
  snapshot_shape xs after final = true -> In x xs ->
  entry_paths (request_call x) /\ forall f, entry_paths (scheduled_call (request_call x) f).
Proof.
  intros * Shape I. destruct (bytes_of_snapshot _ _ _ _ Shape I) as [One Many].
  split.
  - split;[exact (expression_entry _ One)|].
    intros * P. exact (paths_at_publication _ _ _ _ _ One P).
  - intro f. split;[exact (expression_entry _ (Many f))|].
    intros * P. exact (paths_at_publication _ _ _ _ _ (Many f) P).
Qed.

(* A supplied heap need not be a stack in descending address order.
   The exit clock suffices to reuse operands after check, even on a raise. *)
Definition after_check c o :=
  let t := exit_state (before c) o in
  caller_intact c t /\ first_fresh_clock (memory t) <= next t /\
  forall low under image left right x D y visits last,
    scan_operands (machine c) low under image (memory (before c)) left right =
      Some (([],x),(D,y)) ->
    row_decision D x y visits last ->
    (forall count, exists os u, attempts (machine c) left right t os u /\ length os = count) /\
    forall os u, attempts (machine c) left right t os u ->
      Forall (source_matches (machine c) D x y last) os /\
      memory u = memory (before c) /\ next t <= next u.

Lemma check_clock : forall c o, supplied c -> public_exit c o -> after_check c o.
Proof.
  intros c o [Fresh _] Exit.
  assert (Kept : caller_intact c (exit_state (before c) o) /\
    next (before c) <= next (exit_state (before c) o)).
  { destruct o;try contradiction;exact (conj (proj1 Exit) (proj1 (proj2 Exit))). }
  unfold after_check. destruct (exit_state (before c) o) as [V n].
  destruct Kept as [Keep Later]. split;[exact Keep|].
  pose proof (proj1 Keep) as Same. cbn [memory next] in Same,Later. subst V.
  assert (Bound : first_fresh_clock (memory (before c)) <= n).
  { apply fresh_clock_exact. exact (below_later _ _ _ Fresh Later). }
  split;[exact Bound|]. intros * Scan Decision.
  exact (proj2 (proj2 (replay_from_clock _ _ _ _ _ _ _ _ _ _ _ _ Decision Scan n) Bound)).
Qed.

Definition resumed_prefix E ts base state exit :=
  let P := fun s before =>
    resumed_probe E (memory s) (scope_after before []) [] (capacity_after before [] base) 0 exit in
  wp (source_layers E ts (input_slot 4))
    (fun s _ => P s ts)
    (fun s _ => exists before T rest, ts = before ++ T :: rest /\ P s before) state.

Lemma resume_prefix : forall E ts base state exit,
  first_fresh_clock (memory exit) <= next exit ->
  path_prefix E ts base state -> resumed_prefix E ts base state exit.
Proof.
  intros * Fresh Run. unfold path_prefix in Run. unfold resumed_prefix.
  eapply wp_mono;[exact Run| |].
  - intros s r Probe. exact (resume_probe _ _ _ _ _ _ _ Fresh Probe).
  - intros s x (before & T & rest & Eq & Probe).
    exists before,T,rest. exact (conj Eq (resume_probe _ _ _ _ _ _ _ Fresh Probe)).
Qed.

Definition publication_result c t r v both :=
    r = acceptance_value c /\ v = enc_prop (goal c) /\ checked_paths c v both /\
    exists P k ts Q e, v = enc_of_prop P /\ model_accepts c P /\
      evidence c = KernelEntry.native_of_evid k /\ replay_truth c P k /\
      peel P (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
      resumed_prefix (machine c) ts 0 (State (fresh_source P) 5) t /\
      (both = true ->
        let cap := binder_peak (native_of_prop P) in
        resumed_prefix (machine c) ts cap (State (spare_heap cap P) 5) t) /\
      forall M : model (model_context c), Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.

Definition callable_execution c :=
  (exists o, ends (public_entry c) (before c) o /\
    (forall d z, public_entry c d (before c) = Some z -> z = o) /\
    (forall t x, o = Raised t x -> failure_of (machine c) x)) /\
  (forall linear pick tables traversal choices queries inner validate bind types,
    exists o, ends (system_check linear pick tables traversal choices queries inner validate bind types c)
      (before c) o /\ checked_run c o) /\
  (forall o, checked_run c o ->
    public_exit c o /\ o <> Undefined /\ o <> Terminated /\ after_check c o) /\
  forall t r v both, publication_at c t r v both -> publication_result c t r v both.

Lemma execute_callable : forall c, callable c -> callable_execution c.
Proof.
  intros c Call. apply split_call in Call as [Supply Context].
  split.
  { destruct (captured_supplied _ Supply) as [o [[n End] _]].
    exists o. split;[now exists n|]. split.
    - intros d z Early. destruct (proj1 (finished_entry _ _ Supply d Early)) as [k More].
      specialize (More (k+n) ltac:(lia)). rewrite End in More by lia. now injection More.
    - exact (proj2 (proj2 (finished_entry _ _ Supply n (End n (le_n n))))). }
  split.
  { intros linear pick tables traversal choices queries inner validate bind types.
    destruct (system_supplied _ Supply linear pick tables traversal choices queries inner validate bind types)
      as [o [Stop _]].
    exists o. split;[exact Stop|]. destruct linear as [l|].
    - exact (SystemEnd _ _ l pick tables traversal choices queries inner validate bind types Stop).
    - exact (SelectedEnd _ _ pick tables traversal choices queries inner validate bind types Stop). }
  split.
  { intros o Done. destruct (run_safe _ _ Supply Done) as [Exit [U T]].
    exact (conj Exit (conj U (conj T (check_clock _ _ Supply Exit)))). }
  intros t r v both Pub.
  assert (Done : checked_run c (Returned t r) /\ verdict_of r = Publishes v).
  { destruct Pub as [d Run V|Run V];[exact (conj (SourceDepth _ _ d Run) V)|auto]. }
  destruct Done as [Run V].
  destruct (run_publication _ _ _ _ Supply Run V) as (_ & Result & Value & _).
  split;[exact Result|]. split;[exact Value|].
  pose proof (cycle_from_inputs _ _ (execution_inputs _ _ _ _ Supply Run V)) as Cycle.
  assert (Paths : checked_paths c v both).
  { destruct Pub as [d Hit _|Hit _].
    - pose proof (proj1 (guarded_replay _ _ _ _ Supply
        (proj1 (finished_entry _ _ Supply d Hit)) V)) as Guard.
      exact (source_paths _ _ (publication_bytes _ _ (container_witness _ _ Guard Cycle))).
    - exact (selected_paths _ _ (cycle_bytes _ _ Cycle)). }
  split;[exact Paths|].
  destruct Paths as (P & k & ts & Q & e & Val & Goal & Ev & Peel & Truth & First & Second).
  pose proof (proj1 (run_safe _ _ Supply Run)) as Exit.
  pose proof (proj1 (proj2 (check_clock _ _ Supply Exit))) as Fresh.
  destruct (Truth _ Context) as [[l Accept] Holds].
  exists P,k,ts,Q,e. split;[exact Val|]. split.
  2: { split;[exact Ev|]. split;[exact Truth|]. split;[exact Peel|].
       split;[exact (resume_prefix _ _ _ _ t Fresh First)|].
       split;[intro Both;exact (resume_prefix _ _ _ _ t Fresh (Second Both))|exact Holds]. }
  split;[exact Goal|]. exists k,(S (max_term_depth (limits c))),l.
  exact (conj Ev (Accept l (le_n l))).
Qed.

Theorem callable_paths : forall c, callable c ->
  callable_execution c /\ forall f, callable_execution (scheduled_call c f).
Proof.
  intros c Call. split;[exact (execute_callable _ Call)|].
  intro f. apply execute_callable. apply split_call.
  apply split_call in Call as [Supply Context]. exact (conj (resupply _ f Supply) Context).
Qed.

Local Opaque byte_call source_octets.

Definition source_check c := byte_call source_octets (machine c)
  [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Definition byte_execution c :=
  (exists o, ends (source_check c) (before c) o /\
    (forall d z, source_check c d (before c) = Some z -> z = o) /\
    (forall t x, o = Raised t x -> failure_of (machine c) x)) /\
  forall d o, source_check c d (before c) = Some o ->
    public_exit c o /\ o <> Undefined /\ o <> Terminated /\ after_check c o /\
    forall t r v, o = Returned t r -> verdict_of r = Publishes v ->
      publication_result c t r v true.

Lemma execute_bytes : forall c, callable_execution c -> byte_execution c.
Proof.
  intros c [(o & [n Stop] & Unique & Failure) [_ [Safe Publish]]].
  assert (Same : forall d, source_check c d = public_entry c d).
  { intro d. exact (byte_call_exact (machine c)
      [context_argument c; goal_argument c; evidence_argument c; limits_argument c] d). }
  split.
  - exists o. split;[exists n;intros d Later;rewrite Same;now apply Stop|].
    split;[intros d z;rewrite Same;apply Unique|exact Failure].
  - intros d z Run. rewrite Same in Run.
    destruct (Safe _ (SourceDepth _ _ d Run)) as (Exit & U & T & After).
    split;[exact Exit|]. split;[exact U|]. split;[exact T|]. split;[exact After|].
    intros t r v Eq V. subst z. apply Publish. eapply InSource;[exact Run|exact V].
Qed.

Theorem publication_from_bytes : forall c, callable c ->
  byte_execution c /\ forall f, byte_execution (scheduled_call c f).
Proof.
  intros c Call. destruct (callable_paths c Call) as [One Many].
  split;[exact (execute_bytes _ One)|intro f;exact (execute_bytes _ (Many f))].
Qed.
