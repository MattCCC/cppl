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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.



(* First reconstruct the start of every call without relying on replay
   of its return value. Replay then identifies the actual outcome. *)
Lemma chain_starts : forall xs s after,
  spans_valid (caller_spans s xs after) = true ->
  Forall (fun x => live (call_start x)) xs.
Proof.
  induction xs as [|x xs IH]; intros s after Stores;[constructor|].
  change (span_ok (s,call_start x) && spans_valid (caller_spans (call_end x) xs after) = true) in Stores.
  apply andb_true_iff in Stores as [Start More]. unfold span_ok in Start.
  apply store_boundary_exact in Start as [Live Hist].
  constructor;[exact (proj1 (proj2 (history_progress _ _ Hist Live)))|exact (IH _ _ More)].
Qed.

Lemma shape_entry : forall xs after final x,
  snapshot_shape xs after final = true -> In x xs ->
  live (call_start x) /\ supplied (request_call x).
Proof.
  intros * Shape Member. pose proof (shape_supplies _ _ _ Shape) as Ready.
  unfold snapshot_shape in Shape. rewrite !andb_true_iff in Shape.
  pose proof (chain_starts _ _ _ (proj1 (proj1 Shape))) as Live.
  exact (conj (proj1 (Forall_forall _ _) Live _ Member) (proj1 (Forall_forall _ _) Ready _ Member)).
Qed.

Theorem shape_total : forall xs after final x,
  snapshot_shape xs after final = true -> In x xs ->
  let c := request_call x in source_total c /\ orders_total c /\ entry_family c.
Proof.
  intros * Shape Member c. destruct (shape_entry _ _ _ _ Shape Member) as [Live Ready].
  split;[exact (source_termination c Live Ready)|].
  split;[exact (order_termination c Live Ready)|]. intros f.
  exact (conj (source_termination (scheduled_call c f) Live (resupply c f Ready))
    (order_termination (scheduled_call c f) Live (resupply c f Ready))).
Qed.

Theorem checked_series_response : forall xs after final cap,
  check_series xs after final cap = true ->
  advances_store (State [] (opening_limit xs after)) after /\
  (exists events h, audit_lifetimes final = Some (events,h) /\ arena_ok h) /\
  forall x, In x xs ->
    trace_intact x /\ source_response (request_call x) (call_outcome x) /\
    (forall d, cap <= d -> computed_call d x) /\ orders_total (request_call x) /\
    entry_family (request_call x).
Proof.
  intros * Hit. destruct (snapshots_safety _ _ _ _ _ (proj1 (series_common _ _ _ _) Hit))
    as [Advance [Intact Arena]].
  split;[exact Advance|]. split;[exact Arena|]. intros x Member.
  unfold check_series in Hit. apply andb_true_iff in Hit as [Shape Common].
  unfold common_depth in Common. apply forallb_forall with (x:=x) in Common;[|exact Member].
  pose proof (proj1 (proj1 (replay_source_exact _ _) Common)) as Done.
  destruct (shape_entry _ _ _ _ Shape Member) as [Live Ready].
  split;[exact (proj1 (Forall_forall _ _) Intact _ Member)|].
  split;[exact (returned_response _ _ _ Live Ready Done)|].
  split;[intros d Le;exact (computed_deeper _ _ _ Le Done)|].
  exact (proj2 (shape_total _ _ _ _ Shape Member)).
Qed.
