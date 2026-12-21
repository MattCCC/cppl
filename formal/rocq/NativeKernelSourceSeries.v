(* The logical context field of a capture is not evidence. Reconstruct
   it in native insertion order, without changing any runtime argument. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import Syntax Semantics EvidenceReplay NativeContextAdmission NativeBoundedContext
  NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic NativeKernelProgram KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelCallerLifetime NativeKernelArgumentOwners
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelAllocationReplay NativeKernelStackGuards
  NativeKernelLifetimeCapture NativeKernelLifetimePublication NativeKernelCaptureReplay
  NativeKernelCaptureDepth NativeKernelSeriesCertificate NativeKernelStackEvidenceSeries
  NativeKernelSourceDispatch NativeKernelOutputPathTruth.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque kernel byte_call.

Definition with_context c C :=
  Call (machine c) (low_byte_first c) (depth c) (before c)
    (definitions c) (revision c) C (goal c) (evidence c) (limits c)
    (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c).

Definition context_ready x :=
  match bounded_context (rows_of (definitions (request_call x))) with
  | Some _ => true
  | None => false
  end.

Definition checked_inputs xs after final :=
  snapshot_shape xs after final && forallb context_ready xs.

Definition safe_execution c :=
  (exists o, ends (source_check c) (before c) o) /\
  forall o, (exists d, source_check c d (before c) = Some o) \/ checked_run c o ->
    public_exit c o /\ o <> Undefined /\ o <> Terminated /\ after_check c o /\
    let t := exit_state (before c) o in
    caller_intact c t /\ advances_store (before c) t /\
    (forall p, fetch (memory t) p = fetch (memory (before c)) p) /\
    forall p, expired (before c) p -> expired t p.

Lemma safe_bytes : forall c, live (before c) -> supplied c -> safe_execution c.
Proof.
  intros c Live Ready. split.
  - destruct (captured_supplied c Ready) as [o [[n End] _]].
    exists o,n. intros d Later. unfold source_check. rewrite byte_call_exact. exact (End d Later).
  - intros o Hit. assert (Run : checked_run c o).
    { destruct Hit as [[d Done]|Done];[|exact Done].
      unfold source_check in Done. rewrite byte_call_exact in Done. exact (SourceDepth c o d Done). }
    destruct (run_safe c o Ready Run) as [Exit [U T]].
    split;[exact Exit|]. split;[exact U|]. split;[exact T|].
    split;[exact (check_clock c o Ready Exit)|exact (run_preserves c o Live Ready Run)].
Qed.

(* Neither the model context nor the recorded result needs to pass a
   check for operational safety. Only the input image is used here. *)
Theorem snapshot_execution : forall xs after final x,
  snapshot_shape xs after final = true -> In x xs ->
  safe_execution (request_call x) /\ forall f, safe_execution (scheduled_call (request_call x) f).
Proof.
  intros * Shape Member. destruct (shape_entry _ _ _ _ Shape Member) as [Live Ready].
  split;[exact (safe_bytes _ Live Ready)|].
  intro f. exact (safe_bytes (scheduled_call _ f) Live (resupply _ f Ready)).
Qed.

Definition preserved_execution c := byte_execution c /\ safe_execution c.

Theorem checked_inputs_execute : forall xs after final x,
  checked_inputs xs after final = true -> In x xs ->
  let c := request_call x in
  let rows := rows_of (definitions c) in
  exists C, bounded_context rows = Some C /\
    NoDup (map definition_id rows) /\ well_founded (direct_dependency rows) /\
    let actual := with_context c C in
    callable actual /\ source_check actual = source_check c /\
    preserved_execution actual /\
    forall f, preserved_execution (scheduled_call actual f).
Proof.
  intros xs after final x Hit Member c rows.
  unfold checked_inputs in Hit. apply andb_true_iff in Hit as [Shape All].
  destruct (shape_entry _ _ _ _ Shape Member) as [Live Ready].
  pose proof (proj1 (forallb_forall _ _) All x Member) as Ok.
  change (match bounded_context rows with Some _ => true | None => false end = true) in Ok.
  destruct (bounded_context rows) as [C|] eqn:Build;[|discriminate].
  destruct (bounded_context_native_tables _ _ Build) as (Sig & Body & Unique & Founded).
  exists C. split;[reflexivity|]. split;[exact Unique|]. split;[exact Founded|].
  intros actual.
  assert (Call : callable actual).
  { apply split_call. exact (conj Ready (conj Sig Body)). }
  split;[exact Call|]. split;[reflexivity|].
  destruct (publication_from_bytes actual Call) as [Exec Many].
  split;[exact (conj Exec (safe_bytes actual Live Ready))|].
  intro f. exact (conj (Many f) (safe_bytes (scheduled_call actual f) Live (resupply c f Ready))).
Qed.

(* A shape check by itself makes no claim about the recorded result.
   The common-depth check links that result to the byte execution. *)
Theorem series_publication : forall xs after final cap x t r v,
  checked_inputs xs after final = true -> check_series xs after final cap = true ->
  In x xs -> call_outcome x = Returned t r -> verdict_of r = Publishes v ->
  let c := request_call x in
  trace_intact x /\
  (forall d, cap <= d -> source_check c d (before c) = Some (Returned t r)) /\
  exists C, bounded_context (rows_of (definitions c)) = Some C /\
    publication_result (with_context c C) t r v true.
Proof.
  intros * Inputs Hit Member Outcome Verdict c.
  destruct (checked_inputs_execute _ _ _ _ Inputs Member)
    as (C & Build & _ & _ & _ & Same & [[_ Safe] _] & _).
  destruct (proj2 (proj2 (checked_series_response _ _ _ _ Hit)) x Member)
    as (Intact & _ & Computes & _).
  assert (Run : forall d, cap <= d -> source_check c d (before c) = Some (Returned t r)).
  { intros d Later. unfold source_check. rewrite byte_call_exact,<- Outcome.
    exact (Computes d Later). }
  split;[exact Intact|]. split;[exact Run|]. exists C. split;[exact Build|].
  pose proof (Run cap (le_n cap)) as Done. unfold c in Done. rewrite <- Same in Done.
  destruct (Safe cap _ Done) as (_ & _ & _ & _ & Publish).
  exact (Publish t r v eq_refl Verdict).
Qed.
