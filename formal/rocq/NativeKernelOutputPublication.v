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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.


Definition output_prefix E ts base state :=
  let P := fun s before =>
    delivery_probe E (memory s) (scope_after before []) [] (capacity_after before [] base) 0 in
  wp (source_layers E ts (input_slot 4))
    (fun s _ => P s ts)
    (fun s _ => exists before T rest, ts = before ++ T :: rest /\ P s before) state.

Theorem output_prefix_from_bytes : forall E ts base state,
  byte_prefix E ts base state -> output_prefix E ts base state.
Proof.
  intros * Run. unfold byte_prefix in Run. unfold output_prefix.
  eapply wp_mono;[exact Run| |].
  - intros s r Probe. exact (delivery_from_bytes _ _ _ _ _ _ Probe).
  - intros s x (before & T & rest & Eq & Probe).
    exists before,T,rest. exact (conj Eq (delivery_from_bytes _ _ _ _ _ _ Probe)).
Qed.

(* The first pass is available for every selected order. A captured
   source publication also supplies the second pass at its spare capacity.
   A successful scan still requires independent return and allocation data. *)
Definition output_claim c v (both : bool) :=
  exists P k ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\ evidence c = KernelEntry.native_of_evid k /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    length ts <= S (max_term_depth (limits c)) /\
    in_place_policy (machine c) (definitions c) (revision c) (limits c) ts Q e /\
    output_prefix (machine c) ts 0 (State (fresh_source P) 5) /\
    (both = true ->
      let cap := binder_peak (native_of_prop P) in
      output_prefix (machine c) ts cap (State (spare_heap cap P) 5)) /\
    replay_truth c P k.

Lemma ordered_output : forall c v, ordered_bytes c v -> output_claim c v false.
Proof.
  intros * (P & k & ts & Q & e & Val & Goal & Ev & Peel & Eq & Proof & _ & Depth &
    Policy & First & Truth).
  exists P,k,ts,Q,e. split;[exact Val|]. split;[exact Goal|]. split;[exact Ev|].
  split;[exact Peel|]. split;[exact Eq|]. split;[exact Proof|]. split;[exact Depth|].
  split;[exact Policy|]. split;[exact (output_prefix_from_bytes _ _ _ _ First)|].
  split;[discriminate|exact Truth].
Qed.

Lemma source_output : forall c v, byte_publication c v -> output_claim c v true.
Proof.
  intros * (_ & _ & P & k & ts & Q & e & Val & Goal & Ev & Peel & Eq & Proof & Depth &
    Policy & _ & [First Second] & Truth).
  exists P,k,ts,Q,e. split;[exact Val|]. split;[exact Goal|]. split;[exact Ev|].
  split;[exact Peel|]. split;[exact Eq|]. split;[exact Proof|]. split;[exact Depth|].
  split;[exact Policy|]. split.
  - rewrite Eq. exact (output_prefix_from_bytes _ _ _ _ First).
  - split;[intros _;rewrite Eq;exact (output_prefix_from_bytes _ _ _ _ Second)|exact Truth].
Qed.

Definition output_entry c :=
  source_total c /\ orders_total c /\
  (forall o, checked_run c o ->
    safe_response c o /\
    forall t r v, o = Returned t r -> verdict_of r = Publishes v ->
      r = acceptance_value c /\ v = enc_prop (goal c) /\ output_claim c v false) /\
  forall d t r v, public_entry c d (before c) = Some (Returned t r) ->
    verdict_of r = Publishes v ->
    output_claim c v true /\ forall f, replayed_acceptance c t r v f.

Theorem entry_output : forall c, byte_entry c -> output_entry c.
Proof.
  intros * (Source & Orders & Checked & Public).
  split;[exact Source|]. split;[exact Orders|]. split.
  - intros o Done. destruct (Checked o Done) as [Safe End]. split;[exact Safe|].
    intros t r v Eq Verdict. destruct (End t r v Eq Verdict) as [Res [Val Cycle]].
    exact (conj Res (conj Val (ordered_output _ _ Cycle))).
  - intros d t r v Run Pub.
    destruct (Public d t r v Run Pub) as [Proof Replay].
    exact (conj (source_output _ _ Proof) Replay).
Qed.

Theorem output_of_snapshot : forall xs after final x,
  snapshot_shape xs after final = true -> In x xs ->
  output_entry (request_call x) /\ forall f, output_entry (scheduled_call (request_call x) f).
Proof.
  intros * Shape I. destruct (bytes_of_snapshot _ _ _ _ Shape I) as [One Many].
  exact (conj (entry_output _ One) (fun f => entry_output _ (Many f))).
Qed.

Theorem published_output_from_series : forall xs after final cap x t r v,
  check_series xs after final cap = true -> In x xs ->
  call_outcome x = Returned t r -> verdict_of r = Publishes v ->
  let c := request_call x in
  trace_intact x /\ caller_intact c t /\ r = acceptance_value c /\
  output_claim c v true /\
  (forall f, replayed_acceptance c t r v f) /\
  forall f u a w, checked_run (scheduled_call c f) (Returned u a) ->
    verdict_of a = Publishes w ->
    a = r /\ w = v /\ caller_intact c u /\ output_claim (scheduled_call c f) v false.
Proof.
  intros * Check Member Outcome Pub c.
  destruct (published_bytes_from_series _ _ _ _ _ _ _ _ Check Member Outcome Pub)
    as (Trace & Intact & Eq & Proof & Policies & Later).
  split;[exact Trace|]. split;[exact Intact|]. split;[exact Eq|]. split.
  - exact (source_output _ _ Proof).
  - split;[exact Policies|]. intros f u a w Done Answer.
    destruct (Later f u a w Done Answer) as (R & W & Safe & Next).
    exact (conj R (conj W (conj Safe (ordered_output _ _ Next)))).
Qed.
