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
From CppL Require Import NativeKernelSeriesConvergence NativeKernelSeriesWitness.
Import ListNotations.
Local Open Scope nat_scope.



(* Find the first conclusive verdict, including rejection. A bounded
   search never treats a timeout as a refutation. *)
Definition conclusive xs after final d :=
  match series_verdict xs after final d with DepthPending => false | _ => true end.
Definition first_verdict xs after final := search_depth (conclusive xs after final).

Theorem conclusive_exact : forall xs after final d,
  conclusive xs after final d = true <-> series_verdict xs after final d <> DepthPending.
Proof.
  intros. unfold conclusive. destruct (series_verdict xs after final d);split;congruence.
Qed.

Theorem conclusive_monotone : forall xs after final, increasing_test (conclusive xs after final).
Proof.
  intros * d e Le Done. apply conclusive_exact in Done. apply conclusive_exact.
  now rewrite (series_final _ _ _ _ _ Le Done).
Qed.

Theorem first_verdict_exact : forall xs after final cap d,
  first_verdict xs after final cap = Some d <->
  d <= cap /\ series_verdict xs after final d <> DepthPending /\
  forall e, e < d -> series_verdict xs after final e = DepthPending.
Proof.
  intros *. unfold first_verdict. rewrite (search_depth_exact _ (conclusive_monotone _ _ _)).
  unfold first_success. rewrite conclusive_exact. split.
  - intros [[Done Before] Le]. split;[assumption|]. split;[assumption|].
    intros e Lt. specialize (Before e Lt). unfold conclusive in Before.
    destruct (series_verdict xs after final e);congruence.
  - intros [Le [Done Before]]. split;[|assumption]. split;[assumption|].
    intros e Lt. unfold conclusive. now rewrite (Before e Lt).
Qed.

Theorem first_verdict_pending : forall xs after final cap,
  first_verdict xs after final cap = None <-> series_verdict xs after final cap = DepthPending.
Proof.
  intros *. unfold first_verdict. rewrite (search_depth_none _ (conclusive_monotone _ _ _)).
  split.
  - intro All. specialize (All _ (le_n _)). unfold conclusive in All.
    destruct (series_verdict xs after final cap);congruence.
  - intros Pending d Le. destruct (conclusive xs after final d) eqn:Test;[|reflexivity].
    pose proof (conclusive_monotone _ _ _ _ _ Le Test) as Later. apply conclusive_exact in Later.
    contradiction.
Qed.

Theorem first_verdict_later : forall xs after final cap d,
  first_verdict xs after final cap = Some d -> forall k, d <= k ->
  first_verdict xs after final k = Some d /\
  series_verdict xs after final k = series_verdict xs after final d.
Proof.
  intros * Run k Le. apply first_verdict_exact in Run as [Bound [Done Before]].
  split;[apply first_verdict_exact;auto|exact (series_final _ _ _ _ _ Le Done)].
Qed.

Theorem first_matched_threshold : forall xs after final cap d,
  first_verdict xs after final cap = Some d -> series_verdict xs after final d = DepthMatched ->
  series_threshold xs cap = Some d.
Proof.
  intros * Found Matched. apply first_verdict_exact in Found as [Le [Done Earlier]].
  apply series_cut. split;[exact Le|].
  pose proof (proj1 (series_matched _ _ _ _) Matched) as Good.
  unfold check_series in Good. apply andb_true_iff in Good as [Shape Hit].
  intro e;split.
  - intro Run. destruct (Nat.lt_ge_cases e d) as [Lt|Ge];[|assumption].
    assert (Yes : series_verdict xs after final e = DepthMatched).
    { apply series_matched. unfold check_series. now rewrite Shape,Run. }
    rewrite (Earlier e Lt) in Yes. discriminate.
  - intro Later. exact (common_deeper _ _ _ Later Hit).
Qed.

Theorem first_verdict_complete : forall xs after final,
  exists d, first_verdict xs after final d = Some d /\
  (series_verdict xs after final d = DepthMatched <-> exists n, source_history n xs after final) /\
  (series_verdict xs after final d = DepthRejected <-> forall n, ~ source_history n xs after final).
Proof.
  intros *. destruct (series_converges xs after final) as [cap [Ready Later]].
  destruct (first_verdict xs after final cap) as [d|] eqn:Hit.
  2: { apply first_verdict_pending in Hit. contradiction. }
  exists d. split;[exact (proj1 (first_verdict_later _ _ _ _ _ Hit d (le_n _)))|].
  apply first_verdict_exact in Hit as [Le [Done Earlier]].
  destruct (series_verdict xs after final d) eqn:Result;[contradiction| |].
  - assert (History : exists n, source_history n xs after final).
    { apply series_source_exact. exists d. now apply series_matched. }
    split;[now split|]. split;[discriminate|].
    intros No. destruct History as [n Yes]. contradiction (No n Yes).
  - assert (Never : forall n, ~ source_history n xs after final).
    { intros n History. assert (SomeRun : exists n, source_history n xs after final) by now exists n.
      apply series_source_exact in SomeRun as [e Check].
      rewrite (series_permanent _ _ _ _ Result e) in Check. discriminate. }
    split;[|now split]. split;[discriminate|]. intros [n History]. contradiction (Never n History).
Qed.
