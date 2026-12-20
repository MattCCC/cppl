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
Import ListNotations.
Local Open Scope nat_scope.



(* Both a total instruction count and individual gap durations can be
   checked independently of the source recursion depths. *)
Theorem snapshot_starts_live : forall n xs after final ds,
  check_snapshots n xs after final ds = true -> spans_live (journal_spans n xs after).
Proof.
  intros * Hit. exact (proj1 (proj1 (spans_exact _) (snapshot_stores _ _ _ _ _ Hit))).
Qed.

Theorem snapshot_budget : forall n xs after final ds fuel,
  check_snapshots n xs after final ds = true /\ gap_cost (journal_spans n xs after) <= fuel <->
  exists gaps, check_journal n xs after final gaps ds = true /\ gap_size gaps <= fuel.
Proof.
  intros *;split.
  - intros [Hit Bound]. exists (reconstruct plain_platform (journal_spans n xs after)).
    rewrite (reconstructed_cost _ _ (snapshot_stores _ _ _ _ _ Hit)).
    split;[now apply snapshots_reconstruct|assumption].
  - intros [gs [Run Bound]]. apply journal_factor in Run as [Hit Runs]. split;[exact Hit|].
    exact (Nat.le_trans _ _ _ (gap_lower_bound _ _ (snapshot_starts_live _ _ _ _ _ Hit) Runs) Bound).
Qed.

Theorem snapshot_total : forall n xs after final ds k,
  check_snapshots n xs after final ds = true /\ check_total (journal_spans n xs after) k = true <->
  exists gaps, check_journal n xs after final gaps ds = true /\ gap_size gaps = k.
Proof.
  intros *. rewrite total_exact. split.
  - intros [Hit [_ [gs [Runs Len]]]]. exists gs. rewrite journal_factor. auto.
  - intros [gs [Run Len]]. apply journal_factor in Run as [Hit Runs].
    split;[exact Hit|]. split;[exact (snapshot_starts_live _ _ _ _ _ Hit)|now exists gs].
Qed.

Theorem snapshot_durations : forall n xs after final ds ks,
  check_snapshots n xs after final ds = true /\ time_table (journal_spans n xs after) ks = true <->
  exists gaps, check_journal n xs after final gaps ds = true /\ map (@length _) gaps = ks.
Proof.
  intros *;split.
  - intros [Hit Table]. apply (time_table_exact _ _ (snapshot_starts_live _ _ _ _ _ Hit))
      in Table as [gs [Runs Len]]. exists gs. rewrite journal_factor. auto.
  - intros [gs [Run <-]]. apply journal_factor in Run as [Hit Runs].
    exact (conj Hit (table_complete _ _ (snapshot_starts_live _ _ _ _ _ Hit) Runs)).
Qed.

Theorem journal_optimal : forall n xs after final gaps ds,
  check_journal n xs after final gaps ds = true ->
  (gap_cost (journal_spans n xs after) = gap_size gaps <->
   map (@length _) gaps = map span_cost (journal_spans n xs after)).
Proof.
  intros * Run. apply journal_factor in Run as [Hit Runs].
  exact (gap_optimal_iff _ _ (snapshot_starts_live _ _ _ _ _ Hit) Runs).
Qed.

Theorem optimal_journal_exists : forall n xs after final,
  source_history n xs after final <->
  exists gaps ds, check_journal n xs after final gaps ds = true /\
    gap_size gaps = gap_cost (journal_spans n xs after).
Proof.
  intros *;split.
  - rewrite <- snapshots_source. intros [ds Hit].
    exists (reconstruct plain_platform (journal_spans n xs after)),ds.
    exact (conj (snapshots_reconstruct _ _ _ _ _ _ Hit)
      (reconstructed_cost _ _ (snapshot_stores _ _ _ _ _ Hit))).
  - intros (gs & ds & Run & _). exact (journal_sound _ _ _ _ _ _ Run).
Qed.

Theorem mix_journals : forall n xs after final gaps ds other depths,
  check_journal n xs after final gaps ds = true ->
  check_journal n xs after final other depths = true ->
  check_journal n xs after final gaps depths = true.
Proof.
  intros * Left Right. unfold check_journal in *. rewrite andb_true_iff in *.
  exact (conj (proj1 Left) (proj2 Right)).
Qed.
