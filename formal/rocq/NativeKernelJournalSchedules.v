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
From CppL Require Import NativeKernelJournalCosts.
From CppL Require Import NativeKernelBorrowFrame NativeKernelSlotReplacement NativeKernelSelectorReplacement NativeKernelPathReplacement.
From CppL Require Import NativeKernelPathOrder NativeKernelProjectionApart NativeKernelSlotFrame NativeKernelStableInputs.
From CppL Require Import NativeKernelProjectionExchange NativeKernelSelectorExchange NativeKernelWritableProjection NativeKernelPathExchange.
From CppL Require Import NativeKernelCallerPermutation NativeKernelCallerSwaps NativeKernelSwapCoverage NativeKernelEditSelection.
From CppL Require Import NativeKernelEditFront NativeKernelEditPlan NativeKernelEditPlanCoverage NativeKernelResidualSwap.
From CppL Require Import NativeKernelEditMinimum NativeKernelEditStability NativeKernelGapSchedules NativeKernelGapReordering.
Import ListNotations.
Local Open Scope nat_scope.



(* Both positive and negative verdicts are preserved. No validity
   assumption on the initial observation is needed. *)
Theorem planned_journal : forall plans gaps output,
  schedule_gaps plans gaps = Some output ->
  forall n xs after final ds,
  check_journal n xs after final gaps ds = check_journal n xs after final output ds.
Proof.
  intros * Run n xs after final ds.
  assert (Same : check_journal n xs after final gaps ds = true <->
      check_journal n xs after final output ds = true).
  { unfold check_journal. rewrite !andb_true_iff,!capture_decompose,
      (reordered_spans _ _ _ Run). tauto. }
  destruct (check_journal n xs after final gaps ds),(check_journal n xs after final output ds);
    intuition discriminate.
Qed.

Theorem exchanged_journal : forall scripts gaps output,
  exchange_gaps scripts gaps = Some output ->
  forall n xs after final ds,
  check_journal n xs after final gaps ds = check_journal n xs after final output ds.
Proof.
  intros * Run. destruct (proj2 (gap_order_coverage _ _) (ex_intro _ scripts Run)) as [plans Good].
  exact (planned_journal _ _ _ Good).
Qed.

Theorem preserve_shortest_journal : forall n xs after final gaps ds plans output,
  check_journal n xs after final gaps ds = true ->
  gap_size gaps = gap_cost (journal_spans n xs after) ->
  schedule_gaps plans gaps = Some output ->
  check_journal n xs after final output ds = true /\ gap_size output = gap_cost (journal_spans n xs after).
Proof.
  intros * Run Best Order. rewrite <- (planned_journal _ _ _ Order),<- (reorder_total _ _ _ Order).
  now split.
Qed.

Theorem reconstructed_orders_optimal : forall E n xs after final ds,
  check_snapshots n xs after final ds = true -> forall plans output,
  schedule_gaps plans (reconstruct E (journal_spans n xs after)) = Some output ->
  check_journal n xs after final output ds = true /\
  map (@length _) output = map span_cost (journal_spans n xs after).
Proof.
  intros * Hit plans output Order.
  pose proof (snapshots_reconstruct E _ _ _ _ _ Hit) as Run.
  rewrite <- (planned_journal _ _ _ Order),<- (proj1 (reorder_lengths _ _ _ Order)).
  exact (conj Run (reconstructed_lengths _ _ (snapshot_stores _ _ _ _ _ Hit))).
Qed.

Theorem journal_schedule_budget : forall n xs after final gaps ds plans output k,
  check_journal n xs after final gaps ds = true ->
  schedule_gaps plans gaps = Some output ->
  ((exists scripts, exchange_gaps scripts gaps = Some output /\
      check_journal n xs after final output ds = true /\ exchange_size scripts <= k)
    <-> exchange_cost plans <= k).
Proof.
  intros * Run Plan. rewrite <- (planned_journal _ _ _ Plan),Run.
  rewrite <- (exchange_budget _ _ _ Plan k). split.
  - intros [scripts [Done [_ Size]]]. now exists scripts.
  - intros [scripts [Done Size]]. exists scripts. auto.
Qed.
