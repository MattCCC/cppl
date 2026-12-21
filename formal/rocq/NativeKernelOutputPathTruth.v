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

Theorem paths_at_publication : forall c t r v both,
  byte_entry c -> publication_at c t r v both -> checked_paths c v both.
Proof.
  intros * (_ & _ & Checked & Public) Event. destruct Event as [d Run V|Run V].
  - destruct (proj1 (Public d t r v Run V))
      as (_ & _ & P & k & ts & Q & e & Val & Goal & Ev & Peel & Shape & _ &
        _ & _ & _ & [First Second] & Truth).
    exists P,k,ts,Q,e. split;[exact Val|]. split;[exact Goal|]. split;[exact Ev|].
    split;[exact Peel|]. split;[exact Truth|]. rewrite Shape.
    split;[exact (path_prefix_from_bytes _ _ _ _ First)|].
    intros _. exact (path_prefix_from_bytes _ _ _ _ Second).
  - destruct (proj2 (Checked _ Run) t r v eq_refl V)
      as (_ & _ & P & k & ts & Q & e & Val & Goal & Ev & Peel & _ & _ &
        _ & _ & _ & First & Truth).
    exists P,k,ts,Q,e. split;[exact Val|]. split;[exact Goal|]. split;[exact Ev|].
    split;[exact Peel|]. split;[exact Truth|].
    split;[exact (path_prefix_from_bytes _ _ _ _ First)|discriminate].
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
