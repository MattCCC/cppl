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
Import ListNotations.
Local Open Scope nat_scope.



Definition contradicted d x :=
  match check_depth d x with DepthRejected => true | _ => false end.

Definition series_verdict xs after final d :=
  if snapshot_shape xs after final then
    if existsb (contradicted d) xs then DepthRejected
    else if common_depth d xs then DepthMatched else DepthPending
  else DepthRejected.

Theorem contradicted_exact : forall d x, contradicted d x = true <->
  check_depth d x = DepthRejected.
Proof. intros. unfold contradicted. destruct (check_depth d x);split;congruence. Qed.

Theorem series_counterexample : forall d xs,
  existsb (contradicted d) xs = true <->
  exists x, In x xs /\ check_depth d x = DepthRejected.
Proof.
  intros. rewrite existsb_exists. split;intros (x & Ix & Test);exists x;
    split;try exact Ix;now apply contradicted_exact.
Qed.

Theorem counterexample_permanent : forall d xs, existsb (contradicted d) xs = true ->
  forall e, common_depth e xs = false.
Proof.
  intros * Bad e. apply series_counterexample in Bad as (x & Ix & Fail).
  destruct (common_depth e xs) eqn:Test;[|reflexivity].
  unfold common_depth in Test. rewrite forallb_forall in Test.
  specialize (Test x Ix). rewrite (rejected_all_depths _ _ Fail e) in Test. discriminate.
Qed.

Theorem series_matched : forall xs after final d,
  series_verdict xs after final d = DepthMatched <-> check_series xs after final d = true.
Proof.
  intros *. unfold series_verdict,check_series.
  destruct (snapshot_shape xs after final);[|split;discriminate].
  destruct (existsb (contradicted d) xs) eqn:Bad.
  - rewrite (counterexample_permanent _ _ Bad d). split;discriminate.
  - destruct (common_depth d xs);split;intros;try reflexivity;discriminate.
Qed.

Theorem series_rejected : forall xs after final d,
  series_verdict xs after final d = DepthRejected <->
  snapshot_shape xs after final = false \/
  exists x, In x xs /\ check_depth d x = DepthRejected.
Proof.
  intros *. unfold series_verdict. rewrite <- series_counterexample.
  destruct (snapshot_shape xs after final),(existsb (contradicted d) xs),(common_depth d xs);
    intuition discriminate.
Qed.

Theorem series_permanent : forall xs after final d,
  series_verdict xs after final d = DepthRejected ->
  forall e, check_series xs after final e = false.
Proof.
  intros * Bad e. apply series_rejected in Bad. unfold check_series.
  destruct Bad as [Shape|Miss];[now rewrite Shape|].
  rewrite <- series_counterexample in Miss. now rewrite (counterexample_permanent _ _ Miss e),andb_false_r.
Qed.

Theorem series_final : forall xs after final d e, d <= e ->
  series_verdict xs after final d <> DepthPending ->
  series_verdict xs after final e = series_verdict xs after final d.
Proof.
  intros * Le Ready. destruct (series_verdict xs after final d) eqn:Trial;[contradiction| |].
  - apply series_matched in Trial. apply series_matched.
    unfold check_series in *. rewrite andb_true_iff in *.
    exact (conj (proj1 Trial) (common_deeper _ _ _ Le (proj2 Trial))).
  - apply series_rejected in Trial. apply series_rejected.
    destruct Trial as [Shape|(x & Ix & Bad)];[now left|].
    right. exists x. split;[assumption|].
    assert (Done : check_depth d x <> DepthPending) by congruence.
    now rewrite (depth_final _ _ _ Le Done).
Qed.
