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
Import ListNotations.
Local Open Scope nat_scope.



(* Separate stack transitions from allocation evidence. Replacing a
   caller script affects neither a recorded input nor a checked result. *)
Fixpoint caller_spans s xs t : list caller_span :=
  match xs with
  | [] => [(s,t)]
  | x::rest => (s,call_start x)::caller_spans (call_end x) rest t
  end.

Fixpoint capture_chain past xs final :=
  match xs with
  | [] => extends_trace past final
  | x::rest => extends_trace past (before_trace x) && check_capture x &&
      capture_chain (after_trace x) rest final
  end.

Theorem span_count : forall xs s t, length (caller_spans s xs t) = S (length xs).
Proof. induction xs; intros;cbn [length caller_spans];[reflexivity|now rewrite IHxs]. Qed.

Theorem capture_decompose : forall xs s past t final gaps,
  replay_captures s past xs t final gaps = true <->
  capture_chain past xs final = true /\ spans_realized (caller_spans s xs t) gaps.
Proof.
  induction xs as [|x xs IH]; intros s past t final gaps.
  - cbn [caller_spans capture_chain]. split.
    + destruct gaps as [|program [|other tail]]; try discriminate.
      cbn [replay_captures]. rewrite andb_true_iff,check_history_exact.
      intros [Run End]. split;[exact End|constructor;[exact Run|constructor]].
    + intros [End Runs]. inversion Runs as [|p ops ps gs Hit Tail];subst.
      inversion Tail;subst. cbn [replay_captures]. rewrite andb_true_iff,check_history_exact.
      exact (conj Hit End).
  - cbn [caller_spans capture_chain]. destruct gaps as [|ops gs].
    + split; [discriminate|intros [_ Runs]; inversion Runs].
    + cbn [replay_captures]. unfold check_gap.
      rewrite !andb_true_iff,check_history_exact,IH. split.
      * intros [[[Hit Prefix] Ready] [End Rest]]. split;[auto|now constructor].
      * intros [[[Prefix Ready] End] Runs].
        inversion Runs;subst. unfold span_run in *. cbn [fst snd] in *. auto.
Qed.

Theorem captured_supply : forall x, live (call_start x) -> trace_ready x ->
  supplied (request_call x).
Proof.
  intros x Live [[extra Ready] _].
  destruct (lifetime_entry _ _ _ _ _ _ Ready) as (im & selected & events & h & Seen & _).
  exact (observed_supply _ _ _ _ (history_from_zero plain_platform _ Live) Seen).
Qed.

Theorem captured_advancement : forall x, live (call_start x) -> trace_ready x -> checked_capture_run x ->
  advances_store (call_start x) (call_end x) /\ memory (call_end x) = memory (call_start x).
Proof.
  intros * Live Ready Run.
  destruct (run_preserves _ _ Live (captured_supply _ Live Ready) Run) as [Keep [Step _]].
  exact (conj Step (proj1 Keep)).
Qed.

Theorem lifetime_spans_live : forall s past xs t final, lifetime_calls s past xs t final ->
  live s -> spans_live (caller_spans s xs t).
Proof.
  intros * Calls. induction Calls as [s past t final Store Prefix|
    s past x xs t final Store Prefix Ready Call More IH]; intro Live.
  - constructor;[exact Live|constructor].
  - constructor; [exact Live|]. apply IH.
    pose proof (proj1 (proj2 (history_progress _ _ Store Live))) as Start.
    exact (proj1 (proj2 (proj1 (captured_advancement _ Start Ready Call)))).
Qed.

Theorem lifetime_spans : forall s past xs t final, lifetime_calls s past xs t final ->
  live s -> spans_valid (caller_spans s xs t) = true /\ capture_chain past xs final = true.
Proof.
  intros * Calls Live.
  destruct (captured_history_complete _ _ _ _ _ Calls) as [[gaps Replay] _].
  apply capture_decompose in Replay as [End Runs]. split;[|assumption].
  apply spans_exact. split;[exact (lifetime_spans_live _ _ _ _ _ Calls Live)|now exists gaps].
Qed.

Theorem lifetime_gaps_iff : forall s past xs t final, lifetime_calls s past xs t final ->
  live s -> forall gaps, replay_captures s past xs t final gaps = true <->
    spans_realized (caller_spans s xs t) gaps.
Proof.
  intros * Calls Live gaps. rewrite capture_decompose.
  rewrite (proj2 (lifetime_spans _ _ _ _ _ Calls Live)). tauto.
Qed.
