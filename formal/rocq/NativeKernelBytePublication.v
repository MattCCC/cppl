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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition byte_publication c v :=
  public_execution c /\
  fits_storage (machine c) binders (binder_peak (goal c)) /\
  exists P k ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\ evidence c = KernelEntry.native_of_evid k /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    length ts <= S (max_term_depth (limits c)) /\
    in_place_policy (machine c) (definitions c) (revision c) (limits c) ts Q e /\
    physical_handoff c ts Q e /\ bytes_both_passes c ts Q /\ replay_truth c P k.

Lemma publication_bytes : forall c v, container_publication c v -> byte_publication c v.
Proof.
  intros * (Trace & Fit & P & k & ts & Q & e & Val & Goal & Ev & Peel & Eq & Proof & Depth &
    Policy & Hand & Probes & Truth).
  split;[exact Trace|]. split;[exact Fit|]. exists P,k,ts,Q,e.
  split;[exact Val|]. split;[exact Goal|]. split;[exact Ev|]. split;[exact Peel|].
  split;[exact Eq|]. split;[exact Proof|]. split;[exact Depth|].
  split;[exact Policy|]. split;[exact Hand|]. exact (conj (both_byte_prefixes _ _ _ Probes) Truth).
Qed.

(* For the selected evaluation orders the first prefix is obtained
   from the decoded proof. The actual second-pass handoff additionally
   needs the captured source execution. *)
Definition byte_entry c :=
  source_total c /\ orders_total c /\
  (forall o, checked_run c o ->
    safe_response c o /\
    forall t r v, o = Returned t r -> verdict_of r = Publishes v ->
      r = acceptance_value c /\ v = enc_prop (goal c) /\ ordered_bytes c v) /\
  forall d t r v, public_entry c d (before c) = Some (Returned t r) ->
    verdict_of r = Publishes v ->
    byte_publication c v /\ forall f, replayed_acceptance c t r v f.

Theorem entry_bytes : forall c, entry_with_containers c -> byte_entry c.
Proof.
  intros * (Source & Orders & Checked & Public).
  split;[exact Source|]. split;[exact Orders|]. split.
  - intros o Done. destruct (Checked o Done) as [Safe End]. split;[exact Safe|].
    intros t r v Eq Verdict. destruct (End t r v Eq Verdict) as [Res [Val Cycle]].
    exact (conj Res (conj Val (cycle_bytes _ _ Cycle))).
  - intros d t r v Run Pub.
    destruct (proj2 (proj2 (Public d _ Run)) t r v eq_refl Pub) as [_ [Proof Replay]].
    exact (conj (publication_bytes _ _ Proof) Replay).
Qed.

Theorem bytes_of_snapshot : forall xs after final x,
  snapshot_shape xs after final = true -> In x xs ->
  byte_entry (request_call x) /\ forall f, byte_entry (scheduled_call (request_call x) f).
Proof.
  intros * Shape I. destruct (snapshot_containers _ _ _ _ Shape I) as [One Many].
  exact (conj (entry_bytes _ One) (fun f => entry_bytes _ (Many f))).
Qed.

Theorem published_bytes_from_series : forall xs after final cap x t r v,
  check_series xs after final cap = true -> In x xs ->
  call_outcome x = Returned t r -> verdict_of r = Publishes v ->
  let c := request_call x in
  trace_intact x /\ caller_intact c t /\ r = acceptance_value c /\
  byte_publication c v /\
  (forall f, replayed_acceptance c t r v f) /\
  forall f u a w, checked_run (scheduled_call c f) (Returned u a) ->
    verdict_of a = Publishes w ->
    a = r /\ w = v /\ caller_intact c u /\ ordered_bytes (scheduled_call c f) v.
Proof.
  intros * Check Member Outcome Pub c.
  destruct (publication_from_series _ _ _ _ _ _ _ _ Check Member Outcome Pub)
    as (Trace & Intact & Eq & Guard & Cycle & Policies & Later).
  split;[exact Trace|]. split;[exact Intact|]. split;[exact Eq|]. split.
  - exact (publication_bytes _ _ (container_witness _ _ Guard Cycle)).
  - split;[exact Policies|]. intros f u a w Done Answer.
    destruct (Later f u a w Done Answer) as (R & W & Safe & Next).
    exact (conj R (conj W (conj Safe (cycle_bytes _ _ Next)))).
Qed.
