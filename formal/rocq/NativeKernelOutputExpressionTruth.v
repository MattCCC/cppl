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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.


Definition expression_prefix E ts base state :=
  let P := fun s before =>
    expression_probe E (memory s) (scope_after before []) [] (capacity_after before [] base) 0 in
  wp (source_layers E ts (input_slot 4))
    (fun s _ => P s ts)
    (fun s _ => exists before T rest, ts = before ++ T :: rest /\ P s before) state.

Theorem expression_prefix_from_bytes : forall E ts base state,
  byte_prefix E ts base state -> expression_prefix E ts base state.
Proof.
  intros * Run. unfold byte_prefix in Run. unfold expression_prefix.
  eapply wp_mono;[exact Run| |].
  - intros s r Probe. exact (expressions_from_bytes _ _ _ _ _ _ Probe).
  - intros s x (before & T & rest & Eq & Probe).
    exists before,T,rest. exact (conj Eq (expressions_from_bytes _ _ _ _ _ _ Probe)).
Qed.

(* The snapshot is checked before observing a verdict. Captured runs
   and selected argument orders share the same semantic conclusion. *)
Inductive publication_at c t r v : bool -> Prop :=
| InSource : forall d,
    public_entry c d (before c) = Some (Returned t r) ->
    verdict_of r = Publishes v -> publication_at c t r v true
| InSchedule :
    checked_run c (Returned t r) ->
    verdict_of r = Publishes v -> publication_at c t r v false.

Definition expression_truth c :=
  source_total c /\ orders_total c /\
  (forall o, checked_run c o -> safe_response c o) /\
  forall t r v both, publication_at c t r v both ->
    exists P k ts Q e,
      v = enc_of_prop P /\ goal c = native_of_prop P /\
      evidence c = KernelEntry.native_of_evid k /\
      peel P (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
      P = quantified ts Q /\ evidence c = introductions ts e /\
      expression_prefix (machine c) ts 0 (State (fresh_source P) 5) /\
      (both = true ->
        let cap := binder_peak (native_of_prop P) in
        expression_prefix (machine c) ts cap (State (spare_heap cap P) 5)) /\
      replay_truth c P k /\
      forall C, context_of (definitions c) C ->
        forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.

Lemma expression_entry : forall c, byte_entry c -> expression_truth c.
Proof.
  intros c (Source & Orders & Checked & Public).
  split;[exact Source|]. split;[exact Orders|].
  split;[intros o Run;exact (proj1 (Checked o Run))|].
  intros t r v both Event. destruct Event as [d Run V|Run V].
  - destruct (proj1 (Public d t r v Run V))
      as (_ & _ & P & k & ts & Q & e & Val & Goal & Ev & Peel & Shape & Intro &
        _ & _ & _ & [First Second] & Truth).
    exists P,k,ts,Q,e. split;[exact Val|]. split;[exact Goal|]. split;[exact Ev|].
    split;[exact Peel|]. split;[exact Shape|]. split;[exact Intro|].
    split;[rewrite Shape;exact (expression_prefix_from_bytes _ _ _ _ First)|].
    split;[intros _;rewrite Shape;exact (expression_prefix_from_bytes _ _ _ _ Second)|].
    exact (conj Truth (fun C Context => proj2 (Truth C Context))).
  - destruct (proj2 (Checked _ Run) t r v eq_refl V)
      as (_ & _ & P & k & ts & Q & e & Val & Goal & Ev & Peel & Shape & Intro &
        _ & _ & _ & First & Truth).
    exists P,k,ts,Q,e. split;[exact Val|]. split;[exact Goal|]. split;[exact Ev|].
    split;[exact Peel|]. split;[exact Shape|]. split;[exact Intro|].
    split;[exact (expression_prefix_from_bytes _ _ _ _ First)|]. split;[discriminate|].
    exact (conj Truth (fun C Context => proj2 (Truth C Context))).
Qed.

Theorem snapshot_expressions : forall xs after final x,
  snapshot_shape xs after final = true -> In x xs ->
  expression_truth (request_call x) /\
  forall f, expression_truth (scheduled_call (request_call x) f).
Proof.
  intros * Shape I. destruct (bytes_of_snapshot _ _ _ _ Shape I) as [One Many].
  exact (conj (expression_entry _ One) (fun f => expression_entry _ (Many f))).
Qed.
