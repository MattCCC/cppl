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
Import ListNotations.
Local Open Scope nat_scope.



Definition journal_spans n xs after := caller_spans (State [] n) xs after.

(* An observer can omit every caller script. The snapshots are enough
   to check that some script connects each pair of successive states. *)
Definition check_snapshots n xs after final depths :=
  spans_valid (journal_spans n xs after) &&
  capture_chain [] xs final && check_final_trace final && replay_sources depths xs.

Theorem snapshot_stores : forall n xs after final depths,
  check_snapshots n xs after final depths = true ->
  spans_valid (journal_spans n xs after) = true.
Proof.
  intros * Check. unfold check_snapshots in Check. rewrite !andb_true_iff in Check. tauto.
Qed.

Theorem journal_factor : forall n xs after final gaps depths,
  check_journal n xs after final gaps depths = true <->
  check_snapshots n xs after final depths = true /\ spans_realized (journal_spans n xs after) gaps.
Proof.
  intros n xs after final gaps depths. split.
  - intro Check. pose proof (proj1 (journal_sound _ _ _ _ _ _ Check)) as Calls.
    pose proof (proj1 (lifetime_spans _ _ _ _ _ Calls I)) as Valid.
    unfold check_snapshots,journal_spans. unfold check_journal in Check.
    rewrite !andb_true_iff,capture_decompose in Check. rewrite !andb_true_iff.
    tauto.
  - unfold check_journal,check_snapshots,journal_spans.
    rewrite !andb_true_iff,capture_decompose. tauto.
Qed.

Theorem snapshots_reconstruct : forall E n xs after final depths,
  check_snapshots n xs after final depths = true ->
  check_journal n xs after final (reconstruct E (journal_spans n xs after)) depths = true.
Proof.
  intros * Hit. apply journal_factor. split;[exact Hit|].
  exact (spans_reconstruct _ _ (snapshot_stores _ _ _ _ _ Hit)).
Qed.

Theorem snapshots_exact : forall n xs after final depths,
  check_snapshots n xs after final depths = true <->
  exists gaps, check_journal n xs after final gaps depths = true.
Proof.
  intros *;split.
  - intro Hit. eexists. exact (snapshots_reconstruct plain_platform _ _ _ _ _ Hit).
  - intros [gs Hit]. exact (proj1 (proj1 (journal_factor _ _ _ _ _ _) Hit)).
Qed.

Theorem snapshots_source : forall n xs after final,
  (exists depths, check_snapshots n xs after final depths = true) <->
  source_history n xs after final.
Proof.
  intros. rewrite <- journal_exact. split.
  - intros [ds Hit]. apply snapshots_exact in Hit as [gs Hit]. now exists gs,ds.
  - intros (gs & ds & Hit). exists ds. apply snapshots_exact. now exists gs.
Qed.

Theorem snapshots_safety : forall n xs after final depths,
  check_snapshots n xs after final depths = true ->
  advances_store (State [] n) after /\ Forall trace_intact xs /\
  exists events h, audit_lifetimes final = Some (events,h) /\ arena_ok h.
Proof.
  intros * Hit. exact (journal_invariants _ _ _ _ _ _
    (snapshots_reconstruct plain_platform _ _ _ _ _ Hit)).
Qed.

Theorem snapshots_observe : forall n xs after final depths,
  check_snapshots n xs after final depths = true ->
  observations (State [] n) (map request_result xs) after.
Proof.
  intros * Hit. exact (journal_observations _ _ _ _ _ _
    (snapshots_reconstruct plain_platform _ _ _ _ _ Hit)).
Qed.

Theorem snapshots_acceptance : forall n xs after final depths,
  check_snapshots n xs after final depths = true ->
  forall c t r p C, In (c,Returned t r) (map request_result xs) ->
    verdict_of r = Publishes p -> context_of (definitions c) C ->
    r = acceptance_value c /\ p = enc_prop (goal c) /\
    exists P k, goal c = native_of_prop P /\ evidence c = native_of_evid k /\
      (exists l, forall l', l <= l' ->
        kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
      forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros * Hit. exact (journal_acceptance _ _ _ _ _ _
    (snapshots_reconstruct plain_platform _ _ _ _ _ Hit)).
Qed.
