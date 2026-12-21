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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition byte_prefix E ts base state :=
  let P := fun s before =>
    byte_probe E (memory s) (scope_after before []) [] (capacity_after before [] base) 0 in
  wp (source_layers E ts (input_slot 4))
    (fun s _ => P s ts)
    (fun s _ => exists before T rest, ts = before ++ T :: rest /\ P s before) state.

Definition bytes_both_passes c ts Q :=
  let P := quantified ts Q in
  let cap := binder_peak (native_of_prop P) in
  byte_prefix (machine c) ts 0 (State (fresh_source P) 5) /\
  byte_prefix (machine c) ts cap (State (spare_heap cap P) 5).


Definition ordered_bytes c v :=
  exists P k ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\ evidence c = KernelEntry.native_of_evid k /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    (Z.of_nat (max_term_depth (limits c)) < 4294967295)%Z /\
    length ts <= S (max_term_depth (limits c)) /\
    in_place_policy (machine c) (definitions c) (revision c) (limits c) ts Q e /\
    byte_prefix (machine c) ts 0 (State (fresh_source P) 5) /\ replay_truth c P k.

Theorem byte_prefix_from_probe : forall E ts base state,
  prefix_probe E ts base state -> byte_prefix E ts base state.
Proof.
  intros * Run. unfold prefix_probe in Run. unfold byte_prefix.
  eapply wp_mono;[exact Run| |].
  - intros s r Probe. exact (probe_bytes _ _ _ _ _ _ Probe).
  - intros s x (before & T & rest & Eq & Probe).
    exists before,T,rest. exact (conj Eq (probe_bytes _ _ _ _ _ _ Probe)).
Qed.

Theorem cycle_bytes : forall c v, acceptance_cycle c v -> ordered_bytes c v.
Proof.
  intros * (P & k & ts & Q & e & Val & Goal & Ev & Peel & Eq & Proof & Max & Depth & Policy & Truth).
  exists P,k,ts,Q,e.
  split;[exact Val|]. split;[exact Goal|]. split;[exact Ev|]. split;[exact Peel|].
  split;[exact Eq|]. split;[exact Proof|]. split;[exact Max|]. split;[exact Depth|].
  split;[exact Policy|]. split;[|exact Truth]. rewrite Eq.
  exact (byte_prefix_from_probe _ _ _ _ (first_probe _ _ _ _ _ _ _ Policy)).
Qed.

Theorem both_byte_prefixes : forall c ts Q, probes_both_passes c ts Q ->
  bytes_both_passes c ts Q.
Proof.
  intros * [One Two]. split;apply byte_prefix_from_probe;assumption.
Qed.
