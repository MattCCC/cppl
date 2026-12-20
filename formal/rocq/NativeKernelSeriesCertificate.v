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
Import ListNotations.
Local Open Scope nat_scope.



(* The clock, per-call fuel vector and edit programs need not be
   supplied by a producer. The depth cap bounds this search. *)
Definition snapshot_shape xs after final :=
  spans_valid (journal_spans 0 xs after) &&
  capture_chain [] xs final && check_final_trace final.

Definition choose_depths xs after final cap :=
  if snapshot_shape xs after final then minimum_depths xs cap else None.

Definition check_series xs after final cap :=
  snapshot_shape xs after final && common_depth cap xs.

Theorem snapshot_factor : forall n xs after final ds,
  check_snapshots n xs after final ds = true <->
  snapshot_shape xs after final = true /\ n <= opening_limit xs after /\ replay_sources ds xs = true.
Proof.
  intros *. rewrite snapshot_clock_interval. unfold check_snapshots,snapshot_shape.
  rewrite !andb_true_iff. tauto.
Qed.

Theorem check_series_exact : forall xs after final cap,
  check_series xs after final cap = true <->
  exists ds, choose_depths xs after final cap = Some ds.
Proof.
  intros *. unfold choose_depths,check_series. rewrite andb_true_iff,<- minimum_depths_possible.
  destruct (snapshot_shape xs after final);split;[tauto|tauto|intros [H _];discriminate|].
  intros [ds Hit]. discriminate.
Qed.

Theorem series_common : forall xs after final cap,
  check_series xs after final cap = true <->
  check_snapshots (opening_limit xs after) xs after final (List.repeat cap (length xs)) = true.
Proof.
  intros *. rewrite snapshot_factor,<- common_depth_exact.
  unfold check_series. rewrite andb_true_iff. intuition.
Qed.

Theorem choose_depths_spec : forall xs after final cap ds,
  choose_depths xs after final cap = Some ds ->
  depth_bound ds <= cap /\ forall n es, check_snapshots n xs after final es = true <->
    n <= opening_limit xs after /\ Forall2 le ds es.
Proof.
  intros * Run. unfold choose_depths in Run.
  destruct (snapshot_shape xs after final) eqn:Shape;[|discriminate].
  destruct (minimum_depths_spec _ _ _ Run) as [Le Cut].
  split;[exact Le|]. intros. rewrite snapshot_factor,Shape,Cut. tauto.
Qed.

Theorem choice_valid : forall xs after final cap ds,
  choose_depths xs after final cap = Some ds ->
  check_snapshots (opening_limit xs after) xs after final ds = true.
Proof.
  intros * Hit. apply (proj2 (proj2 (choose_depths_spec _ _ _ _ _ Hit) _ _)).
  split;[reflexivity|]. clear Hit. induction ds;constructor;auto.
Qed.

Theorem series_from_snapshot : forall n xs after final ds,
  check_snapshots n xs after final ds = true ->
  check_series xs after final (depth_bound ds) = true.
Proof.
  intros * Hit. apply snapshot_factor in Hit as [Shape [_ Run]].
  unfold check_series. rewrite Shape. exact (largest_depth _ _ Run).
Qed.

Theorem series_at_least : forall xs after final cap ds,
  choose_depths xs after final cap = Some ds -> forall k,
  check_series xs after final k = true <-> depth_bound ds <= k.
Proof.
  intros * Run k. unfold choose_depths in Run. unfold check_series.
  destruct (snapshot_shape xs after final);[|discriminate].
  exact (minimum_depths_cut _ _ _ Run k).
Qed.

Theorem series_unbounded : forall xs after final,
  (exists cap, check_series xs after final cap = true) <->
  snapshot_shape xs after final = true /\
  Forall (fun x => source_call x /\ call_outcome x <> Undefined /\ call_outcome x <> Terminated) xs.
Proof.
  intros *. rewrite <- sources_witness,one_depth_suffices. unfold check_series.
  split.
  - intros [cap Run]. apply andb_true_iff in Run as [Shape Hit]. split;[assumption|now exists cap].
  - intros [Shape [cap Hit]]. exists cap. now rewrite Shape,Hit.
Qed.
