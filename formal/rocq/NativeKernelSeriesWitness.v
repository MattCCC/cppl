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
Import ListNotations.
Local Open Scope nat_scope.



Definition replay_start xs after := opening_limit xs after.
Definition replay_spans xs after := journal_spans (replay_start xs after) xs after.
Definition replay_scripts E xs after := reconstruct E (replay_spans xs after).

(* Correspondence includes exceptional calls. It concerns completed
   executions of public_entry in the model. *)
Theorem series_source_exact : forall xs after final,
  (exists cap, check_series xs after final cap = true) <->
  exists n, source_history n xs after final.
Proof.
  intros *;split.
  - intros [cap Hit]. apply series_common in Hit. exists (opening_limit xs after).
    apply snapshots_source. eexists. exact Hit.
  - intros [n History]. apply snapshots_source in History as [ds Hit].
    exists (depth_bound ds). exact (series_from_snapshot _ _ _ _ _ Hit).
Qed.

Theorem choice_replay : forall E xs after final cap ds,
  choose_depths xs after final cap = Some ds ->
  check_journal (replay_start xs after) xs after final (replay_scripts E xs after) ds = true.
Proof.
  intros * Hit. exact (snapshots_reconstruct E _ _ _ _ _ (choice_valid _ _ _ _ _ Hit)).
Qed.

Theorem choice_replay_budget : forall E xs after final cap ds,
  choose_depths xs after final cap = Some ds ->
  gap_size (replay_scripts E xs after) = gap_cost (replay_spans xs after) /\ depth_bound ds <= cap.
Proof.
  intros * Hit. split;[|exact (proj1 (choose_depths_spec _ _ _ _ _ Hit))].
  exact (reconstructed_cost E _ (snapshot_stores _ _ _ _ _ (choice_valid _ _ _ _ _ Hit))).
Qed.

Theorem choice_all_witnesses : forall xs after final cap ds,
  choose_depths xs after final cap = Some ds ->
  forall n gaps es, check_journal n xs after final gaps es = true <->
  n <= replay_start xs after /\ Forall2 le ds es /\ spans_realized (journal_spans n xs after) gaps.
Proof.
  intros * Hit n gaps es. unfold replay_start.
  rewrite journal_factor,(proj2 (choose_depths_spec _ _ _ _ _ Hit)). tauto.
Qed.

Theorem series_budget_exact : forall xs after final cap budget,
  check_series xs after final cap = true /\ gap_cost (replay_spans xs after) <= budget <->
  exists n gaps ds, check_journal n xs after final gaps ds = true /\
    depth_bound ds <= cap /\ gap_size gaps <= budget.
Proof.
  intros *;split.
  - intros [Hit Bound]. apply check_series_exact in Hit as [ds Chosen].
    exists (replay_start xs after),(replay_scripts plain_platform xs after),ds.
    destruct (choice_replay_budget plain_platform _ _ _ _ _ Chosen) as [Size Le].
    rewrite Size. exact (conj (choice_replay _ _ _ _ _ _ Chosen) (conj Le Bound)).
  - intros (n & gaps & ds & Hit & Le & Bound).
    apply journal_factor in Hit as [Good Runs]. split.
    + pose proof (series_from_snapshot _ _ _ _ _ Good) as Series.
      unfold check_series in *. apply andb_true_iff in Series as [Ok Depth].
      exact (proj2 (andb_true_iff _ _) (conj Ok (common_deeper _ _ _ Le Depth))).
    + pose proof (latest_cost_minimum _ _ _ _ _ Good) as Clock.
      pose proof (gap_lower_bound _ _ (proj1 (proj1 (spans_exact _) (snapshot_stores _ _ _ _ _ Good))) Runs)
        as Work. unfold replay_spans,replay_start. lia.
Qed.

Theorem series_acceptance : forall xs after final cap,
  check_series xs after final cap = true ->
  forall c t r p C, In (c,Returned t r) (map request_result xs) ->
    verdict_of r = Publishes p -> context_of (definitions c) C ->
    r = acceptance_value c /\ p = enc_prop (goal c) /\
    exists P k, goal c = native_of_prop P /\ evidence c = native_of_evid k /\
      (exists l, forall l', l <= l' ->
        kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
      forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros * Hit. exact (snapshots_acceptance _ _ _ _ _ (proj1 (series_common _ _ _ _) Hit)).
Qed.
