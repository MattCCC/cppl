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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.




(* Both the original interpreter and all completed system orders go
   through this implication. None of the logical witness fields in the
   request is used to establish the representation premises. *)
Definition acceptance_cycle c v :=
  exists P k ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\ evidence c = KernelEntry.native_of_evid k /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    (Z.of_nat (max_term_depth (limits c)) < 4294967295)%Z /\
    length ts <= S (max_term_depth (limits c)) /\
    in_place_policy (machine c) (definitions c) (revision c) (limits c) ts Q e /\
    replay_truth c P k.

Theorem cycle_from_inputs : forall c v, acceptance_inputs c v -> acceptance_cycle c v.
Proof.
  intros * (P & k & Value & Goal & (Ctx & Lim & Max & Fit & Evidence) & Decode & Good & Checked).
  destruct (peel P (evidence c) (S (max_term_depth (limits c)))) as [[ts Q] e] eqn:Prefix.
  destruct (peel_exact _ _ _ _ _ _ Prefix) as (Eq & Ev & Types & Depth).
  exists P,k,ts,Q,e. split;[exact Value|]. split;[exact Goal|].
  split;[rewrite <- evidence_entry; symmetry; exact (encoded_evid _ _ Decode)|].
  split;[exact Prefix|]. split;[exact Eq|]. split;[exact Ev|].
  split;[exact Max|]. split;[exact Depth|]. split.
  - rewrite Eq in Fit. rewrite Ev in Evidence.
    pose proof (proj1 (inner_fits ts Q e Fit Evidence)) as Fits.
    exact (in_place_passes _ _ _ _ _ _ _ Fits (one_policy_storage _ _ _ _ _ _ _
      (replay_policy (validate_spec type_of_ok describe_kind_holds) check_under_holds
        (machine c) _ (revision c) _ ts Q e Ctx Lim Max Fit Evidence Types Depth))).
  - intros C Compatible. pose proof (checked_in_context _ _ _ _ Good Checked C Compatible) as Test.
    split;[exact Test|]. destruct Test as [fuel Enough].
    intros M. eapply kernel_check_at_normal_sound;
      [exact check_certificate_sound|exact (Enough fuel (le_n fuel))].
Qed.

Definition all_checked_exits c :=
  forall o, checked_run c o ->
    safe_response c o /\
    forall t r v, o = Returned t r -> verdict_of r = Publishes v ->
      r = acceptance_value c /\ v = enc_prop (goal c) /\ acceptance_cycle c v.

Definition entry_complete c :=
  source_total c /\ orders_total c /\ all_checked_exits c.

Theorem complete_from_supply : forall c, live (before c) -> supplied c -> entry_complete c.
Proof.
  intros * Live Supply.
  split;[exact (source_termination _ Live Supply)|].
  split;[exact (order_termination _ Live Supply)|].
  intros o Done. split;[exact (checked_response _ _ Live Supply Done)|].
  intros t r v -> Pub. destruct (run_publication _ _ _ _ Supply Done Pub) as (_ & Result & Value & _).
  exact (conj Result (conj Value (cycle_from_inputs _ _ (execution_inputs _ _ _ _ Supply Done Pub)))).
Qed.

(* Validating the shape does not compare any result with the interpreter.
   Every outcome in the conclusion is produced by a checked execution. *)
Theorem snapshot_orders : forall xs after final x,
  snapshot_shape xs after final = true -> In x xs ->
  entry_complete (request_call x) /\ forall f, entry_complete (scheduled_call (request_call x) f).
Proof.
  intros * Shape Member. destruct (shape_entry _ _ _ _ Shape Member) as [Live Ready].
  split;[exact (complete_from_supply _ Live Ready)|].
  intros f. exact (complete_from_supply (scheduled_call _ f) Live (resupply _ f Ready)).
Qed.

Theorem publication_from_series : forall xs after final cap x t r v,
  check_series xs after final cap = true -> In x xs ->
  call_outcome x = Returned t r -> verdict_of r = Publishes v ->
  let c := request_call x in
  trace_intact x /\ caller_intact c t /\ r = acceptance_value c /\
  guarded_acceptance c v /\ acceptance_cycle c v /\
  (forall f, replayed_acceptance c t r v f) /\
  forall f u a w, checked_run (scheduled_call c f) (Returned u a) ->
    verdict_of a = Publishes w ->
    a = r /\ w = v /\ caller_intact c u /\ acceptance_cycle (scheduled_call c f) v.
Proof.
  intros * Hit Member Outcome Pub c.
  destruct (proj2 (proj2 (checked_series_response _ _ _ _ Hit)) x Member)
    as (Intact & Response & Computes & _).
  destruct Response as (Safe & _ & Guarded).
  destruct (Guarded t r v Outcome Pub) as [Guard Replays].
  unfold check_series in Hit. apply andb_true_iff in Hit as [Shape Common].
  destruct (snapshot_orders _ _ _ _ Shape Member) as [[_ [_ Family]] Schedules].
  specialize (Computes cap (le_n cap)). unfold computed_call in Computes. rewrite Outcome in Computes.
  destruct (proj2 (Family _ (SourceDepth c _ cap Computes)) t r v eq_refl Pub)
    as (Result & Value & Cycle).
  destruct Safe as (Exit & _). rewrite Outcome in Exit.
  split;[exact Intact|]. split;[exact (proj1 Exit)|]. split;[exact Result|].
  split;[exact Guard|]. split;[exact Cycle|]. split;[exact Replays|].
  intros f u a w Done Published.
  destruct (proj2 (proj2 (Schedules f)) _ Done) as [Response Later].
  destruct (Later u a w eq_refl Published) as (A & W & Other).
  assert (Same : w = v) by (rewrite W,Value;reflexivity).
  split;[rewrite A,Result;reflexivity|]. split;[exact Same|].
  split;[exact (proj1 (proj1 Response))|]. rewrite <- Same. exact Other.
Qed.
