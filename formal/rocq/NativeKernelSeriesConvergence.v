From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxOperands NativeCxxMachine NativeCxxPlatform NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelUniversalPublication NativeKernelLiveEntry NativeKernelLivePublication
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners NativeKernelMemoryEntry
  NativeKernelPublicHistory NativeKernelMemoryImage NativeKernelImageStorage NativeKernelRepresentation NativeKernelObservedInputs NativeKernelImagePublication NativeKernelAllocationTickets NativeKernelAllocationState
  NativeKernelAllocationLog NativeKernelAllocationCoverage NativeKernelAllocationImage
  NativeKernelAllocationFrame NativeKernelAllocationSnapshot NativeKernelAllocationPublication NativeKernelRecordedCalls.
From CppL Require Import NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources NativeKernelTracePressure.
From CppL Require Import NativeKernelGrantOwnership NativeKernelImageClearance NativeKernelOwnerStorage NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelAllocationReconcile NativeKernelUniqueBase NativeKernelAddressEvent NativeKernelAddressLog.
From CppL Require Import NativeKernelDistinctBase NativeKernelNumberRecovery NativeKernelNumberStream NativeKernelGrantOrdinal.
From CppL Require Import NativeKernelGrantPosition NativeKernelGrantOccurrence NativeKernelAddressReuse NativeKernelOriginList.
From CppL Require Import NativeKernelOwnerOrigins NativeKernelLiveOrigin NativeKernelImageContinuation NativeKernelImagePositions.
From CppL Require Import NativeKernelReleaseOrigin NativeKernelTaggedTrace NativeKernelTagCompleteness NativeKernelLifetimeAudit.
From CppL Require Import NativeKernelAuditPositions NativeKernelAddressImage.
From CppL Require Import NativeKernelLifetimeSource NativeKernelRecordedPublication NativeKernelLifetimeImage.
From CppL Require Import NativeKernelOriginProtection NativeKernelLifetimeEntry NativeKernelLifetimePrefixes.
From CppL Require Import NativeKernelLifetimeCapture.
From CppL Require Import NativeKernelLifetimeSeries NativeKernelLifetimeSnapshot.
From CppL Require Import NativeKernelLifetimePublication NativeKernelOwnerCuts NativeKernelOwnerCandidates NativeKernelOwnerAmbiguity NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelPublicLocations.
From CppL Require Import NativeKernelCaptureCheck NativeKernelCallerResponse.
From CppL Require Import NativeKernelCaptureReplay.
From CppL Require Import NativeKernelCaptureDepth.
From CppL Require Import NativeKernelSourceJournal.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations NativeKernelStackOwners NativeKernelSubtractionInputs.
From CppL Require Import NativeKernelBoundaryKeys NativeKernelRootRewrite NativeKernelLinkedCells NativeKernelFreshExtension.
From CppL Require Import NativeKernelCellRestore NativeKernelHistoryBoundary NativeKernelHistoryInitial NativeKernelStoreBoundary.
From CppL Require Import NativeKernelCallerExpiry NativeKernelBorrowWindow NativeKernelAssignProjection NativeKernelCellDistance.
From CppL Require Import NativeKernelCallerExchange NativeKernelRetireDistance NativeKernelHistoryCost NativeKernelHistoryLower.
From CppL Require Import NativeKernelHistoryMinimum NativeKernelHistoryDuration NativeKernelHistoryLengths NativeKernelCallerSpans.
From CppL Require Import NativeKernelSpanTimetable NativeKernelSpanTotal.
From CppL Require Import NativeKernelCaptureSpans.
From CppL Require Import NativeKernelSnapshotJournal.
From CppL Require Import NativeKernelJournalClock.
From CppL Require Import NativeKernelDepth NativeKernelCommonDepth NativeKernelDepthBisection NativeKernelSeriesThreshold.
From CppL Require Import NativeKernelDepthVector.
From CppL Require Import NativeKernelSeriesCertificate.
From CppL Require Import NativeKernelDepthVerdict.
From CppL Require Import NativeKernelSeriesVerdict.
Import ListNotations.
Local Open Scope nat_scope.



(* Every call has actual inputs in the starting store, even when the
   producer recorded the wrong outcome for an earlier call. *)
Theorem chain_supplies : forall xs s past after final,
  spans_valid (caller_spans s xs after) = true ->
  capture_chain past xs final = true ->
  Forall (fun x => supplied (request_call x)) xs.
Proof.
  induction xs as [|x xs IH]; intros s past after final Stores Chain;[constructor|].
  change (span_ok (s,call_start x) && spans_valid (caller_spans (call_end x) xs after) = true) in Stores.
  apply andb_true_iff in Stores as [Start More]. unfold span_ok in Start.
  apply store_boundary_exact in Start as [Live Hist].
  cbn [capture_chain] in Chain. rewrite !andb_true_iff,check_capture_exact in Chain.
  destruct Chain as [[Prefix Ready] Later]. constructor.
  - exact (captured_supply _ (proj1 (proj2 (history_progress _ _ Hist Live))) Ready).
  - exact (IH _ _ _ _ More Later).
Qed.

Theorem shape_supplies : forall xs after final, snapshot_shape xs after final = true ->
  Forall (fun x => supplied (request_call x)) xs.
Proof.
  intros * Hit. unfold snapshot_shape in Hit. rewrite !andb_true_iff in Hit.
  exact (chain_supplies _ _ _ _ _ (proj1 (proj1 Hit)) (proj2 (proj1 Hit))).
Qed.

Definition all_decided xs d := Forall (fun x => check_depth d x <> DepthPending) xs.

Theorem decided_later : forall xs d e, d <= e -> all_decided xs d -> all_decided xs e.
Proof.
  intros * Le All. unfold all_decided in *. rewrite Forall_forall in *.
  intros x Ix. rewrite (depth_final _ _ _ Le (All x Ix)). exact (All x Ix).
Qed.

Theorem decided_complete : forall xs, Forall (fun x => supplied (request_call x)) xs ->
  exists d, all_decided xs d.
Proof.
  intros xs Good. induction Good as [|x xs Input More [d Tail]].
  - exists 0. constructor.
  - destruct (captured_supplied _ Input) as [o [[n Ends] Exit]].
    exists (Nat.max n d). constructor.
    + intro Pending. unfold check_depth in Pending. apply response_pending in Pending.
      unfold call_start in Pending. rewrite (Ends _ (Nat.le_max_l n d)) in Pending. discriminate.
    + exact (decided_later _ _ _ (Nat.le_max_r _ _) Tail).
Qed.

Theorem decided_match : forall xs d, all_decided xs d ->
  existsb (contradicted d) xs = false -> common_depth d xs = true.
Proof.
  intros xs d All NoneBad. unfold all_decided in All. rewrite Forall_forall in All.
  unfold common_depth. apply forallb_forall. intros x Ix. apply depth_matched.
  specialize (All x Ix). destruct (check_depth d x) eqn:Trial;[contradiction|reflexivity|].
  assert (SomeBad : existsb (contradicted d) xs = true).
  { apply series_counterexample. now exists x. }
  congruence.
Qed.

Theorem decided_verdict : forall xs d, all_decided xs d ->
  forall after final, series_verdict xs after final d <> DepthPending.
Proof.
  intros * All after final. unfold series_verdict.
  destruct (snapshot_shape xs after final);[|discriminate].
  destruct (existsb (contradicted d) xs) eqn:Bad;[discriminate|].
  rewrite (decided_match _ _ All Bad). discriminate.
Qed.

Theorem series_converges : forall xs after final,
  exists d, series_verdict xs after final d <> DepthPending /\
    forall e, d <= e -> series_verdict xs after final e = series_verdict xs after final d.
Proof.
  intros xs after final.
  assert (Ready : exists d, series_verdict xs after final d <> DepthPending).
  { destruct (snapshot_shape xs after final) eqn:Shape.
    - destruct (decided_complete _ (shape_supplies _ _ _ Shape)) as [d Good].
      exists d. exact (decided_verdict _ _ Good _ _).
    - exists 0. unfold series_verdict. rewrite Shape. discriminate. }
  destruct Ready as [d Hit]. exists d. split;[exact Hit|].
  intros e Le. exact (series_final _ _ _ _ _ Le Hit).
Qed.
