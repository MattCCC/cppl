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



(* When the initial clock is unknown, the first observed stack gives
   an exact interval of admissible values. *)
Definition opening_state xs after :=
  match xs with [] => after | x::_ => call_start x end.

Definition opening_limit xs after := origin_limit (opening_state xs after).

Definition remaining_spans xs after : list caller_span :=
  match xs with
  | [] => []
  | x::rest => caller_spans (call_end x) rest after
  end.

Theorem opening_split : forall n xs after, journal_spans n xs after =
  (State [] n,opening_state xs after)::remaining_spans xs after.
Proof. intros n [|x xs] after;reflexivity. Qed.

Theorem opening_valid : forall n xs after,
  spans_valid (journal_spans n xs after) = true <->
  live (opening_state xs after) /\ n <= opening_limit xs after /\
  spans_valid (remaining_spans xs after) = true.
Proof.
  intros *. rewrite opening_split. unfold spans_valid,span_ok,opening_limit.
  cbn [forallb fst snd]. rewrite andb_true_iff,store_boundary_exact,initial_interval.
  assert (Empty : live (State [] n)) by exact I. tauto.
Qed.

Theorem snapshot_clock_interval : forall n xs after final ds,
  check_snapshots n xs after final ds = true <->
  check_snapshots 0 xs after final ds = true /\ n <= opening_limit xs after.
Proof.
  intros *. unfold check_snapshots. rewrite !andb_true_iff,!opening_valid. intuition lia.
Qed.

Theorem snapshot_latest : forall xs after final ds,
  check_snapshots (opening_limit xs after) xs after final ds = true <->
  exists n, check_snapshots n xs after final ds = true.
Proof.
  intros *. split; [intro Good;now exists (opening_limit xs after)|].
  intros [n Hit]. apply snapshot_clock_interval in Hit.
  apply snapshot_clock_interval. split;[tauto|reflexivity].
Qed.

Theorem opening_cost : forall n xs after, n <= opening_limit xs after ->
  gap_cost (journal_spans n xs after) + n = gap_cost (journal_spans 0 xs after).
Proof.
  intros * Le. unfold opening_limit in Le.
  assert (Below : forall t, origin_limit t <= next t).
  { intros [M k]. unfold origin_limit. cbn [next memory].
    induction M as [|[a c] rest IH];[reflexivity|].
    cbn [map fold_right fst]. exact (Nat.le_trans _ _ _ (Nat.le_min_r _ _) IH). }
  pose proof (Below (opening_state xs after)).
  rewrite !opening_split.
  change (history_cost (State [] n) (opening_state xs after) + gap_cost (remaining_spans xs after) + n =
    history_cost (State [] 0) (opening_state xs after) + gap_cost (remaining_spans xs after)).
  unfold history_cost. cbn [next memory]. lia.
Qed.

Theorem latest_cost_minimum : forall n xs after final ds,
  check_snapshots n xs after final ds = true ->
  gap_cost (journal_spans (opening_limit xs after) xs after) <= gap_cost (journal_spans n xs after).
Proof.
  intros * Hit. apply snapshot_clock_interval in Hit as [_ Le].
  pose proof (opening_cost _ _ _ Le).
  pose proof (opening_cost _ _ _ (le_n (opening_limit xs after))). lia.
Qed.

Theorem latest_cost_unique : forall n xs after final ds,
  check_snapshots n xs after final ds = true ->
  gap_cost (journal_spans n xs after) = gap_cost (journal_spans (opening_limit xs after) xs after) ->
  n = opening_limit xs after.
Proof.
  intros * Hit Same. apply snapshot_clock_interval in Hit as [_ Le].
  pose proof (opening_cost _ _ _ Le).
  pose proof (opening_cost _ _ _ (le_n (opening_limit xs after))). lia.
Qed.
