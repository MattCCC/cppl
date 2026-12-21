(* Start with the caller's image, before a response or execution depth is
   known. Captured code uses the byte dispatch. Other plans are the
   interpreter's supported argument and linear evaluation orders. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import Syntax Linear NativeExecution NativeCxxValue NativeCxxMachine
  NativeCxxLogic NativeKernelEncoding NativeKernelProgram NativeBoundedContext KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelCallerLifetime NativeKernelArgumentOwners
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelAllocationReplay
  NativeKernelStackGuards NativeKernelStackFamily NativeKernelStackExecution NativeKernelStackSelected
  NativeKernelStackOrderTruth NativeKernelPublicStack NativeKernelSourceDispatch
  NativeKernelOutputExpressionTruth NativeKernelOutputPathTruth NativeKernelSourceSeries
  NativeKernelInputIdentity NativeKernelInputPublication NativeKernelPublicationStages
  NativeKernelLifetimeCapture NativeKernelLifetimePublication NativeKernelSeriesCertificate
  NativeKernelStackEvidenceSeries NativeKernelCaptureDepth.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque kernel byte_call.

Definition admits_rows c :=
  match bounded_context (rows_of (definitions c)) with Some _ => true | None => false end.

Definition entry_check c im := check_caller c im (before c) && admits_rows c.

Definition source_plan p := match p with Captured => true | Selected _ _ _ _ _ _ _ _ _ _ => false end.

Definition execute_from_bytes p c :=
  match p with Captured => source_check c | _ => execute p c end.

Lemma plan_exact : forall p c d, execute_from_bytes p c d = execute p c d.
Proof.
  intros [] c d;[|reflexivity].
  cbn [execute_from_bytes execute]. unfold source_check. rewrite byte_call_exact. reflexivity.
Qed.

Definition entry_post c p o :=
  safe_response c o /\ after_check c o /\
  identified_inputs c (before c) /\ identified_inputs c (exit_state (before c) o) /\
  (source_plan p = true -> forall t x, o = Raised t x -> failure_of (machine c) x) /\
  forall t r v, o = Returned t r -> verdict_of r = Publishes v ->
    observed_publication c t r v (source_plan p) /\ acceptance_cycle c v /\
    (source_plan p = true -> staged_publication c t r v).

Lemma plan_post : forall c p o, live (before c) -> supplied c -> admits_rows c = true ->
  completed p c o -> entry_post c p o.
Proof.
  intros c p o Live Ready Rows Done.
  pose proof (plan_is_checked _ _ _ Done) as Run.
  pose proof (checked_response _ _ Live Ready Run) as Safe.
  pose proof (inputs_identified c (before c) Ready eq_refl) as Start.
  pose proof (inputs_identified c _ Ready (proj1 (proj1 (run_preserves _ _ Live Ready Run)))) as Finish.
  split;[exact Safe|]. split;[exact (check_clock _ _ Ready (proj1 Safe))|].
  split;[exact Start|]. split;[exact Finish|]. split.
  { destruct p;[|discriminate]. intros _ t x Eq. destruct Done as [d Hit].
    exact (proj2 (proj2 (finished_entry c o Ready d (Hit d (le_n d)))) t x Eq). }
  intros t r v -> Pub. split.
  - unfold admits_rows in Rows.
    destruct (bounded_context (rows_of (definitions c))) as [C|] eqn:Build;[|discriminate].
    destruct (bounded_context_native_tables _ _ Build) as (Sig & Body & _).
    assert (Call : callable (with_context c C)).
    { apply split_call. exact (conj Ready (conj Sig Body)). }
    eapply identify_result;[exact Start|exact Finish|exact Build|].
    apply (proj2 (proj2 (proj2 (execute_callable _ Call)))).
    destruct p.
    + destruct Done as [d Hit]. exact (InSource (with_context c C) t r v d (Hit d (le_n d)) Pub).
    + exact (InSchedule _ _ _ _ (context_run _ _ _ Run) Pub).
  - split;[exact (cycle_from_inputs _ _ (execution_inputs _ _ _ _ Ready Run Pub))|].
    destruct p;[|discriminate]. intro. exact (returned_stages _ _ _ _ Ready Done Pub).
Qed.

Definition checked_entry c im :=
  forall p,
    (exists! o, ends (execute_from_bytes p c) (before c) o) /\
    forall o, ends (execute_from_bytes p c) (before c) o ->
      entry_post c p o /\ check_caller c im (exit_state (before c) o) = true.

Theorem image_execution : forall c im, entry_check c im = true -> checked_entry c im.
Proof.
  intros c im Hit p. unfold entry_check in Hit. apply andb_true_iff in Hit as [Check Rows].
  destruct (execution_from_stack _ _ Check) as [Total [_ Post]].
  assert (Same : forall o, ends (execute_from_bytes p c) (before c) o <-> completed p c o).
  { intro o. unfold completed,ends. split;intros [n End];exists n;intros d Later.
    - rewrite <- plan_exact. exact (End d Later).
    - rewrite plan_exact. exact (End d Later). }
  split.
  - destruct (Total p) as [o [Stop Unique]].
    exists o. split;[exact (proj2 (Same o) Stop)|].
    intros z Other. exact (Unique z (proj1 (Same z) Other)).
  - intros o End. apply Same in End.
    split;[exact (plan_post _ _ _ (proj1 (proj1 (caller_exact _ _) Check))
      (caller_supplied _ _ Check) Rows End)|].
    exact (proj2 (proj2 (proj2 (Post _ (plan_is_checked _ _ _ End))))).
Qed.

(* Input-only snapshots suffice for fresh executions at any allocation
   schedule. There is no equality premise about the recorded return. *)
Theorem input_execution : forall xs after final x,
  checked_inputs xs after final = true -> In x xs ->
  let c := request_call x in
  (forall p o, completed p c o -> entry_post c p o) /\
  forall f p o, completed p (scheduled_call c f) o -> entry_post (scheduled_call c f) p o.
Proof.
  intros * Inputs Member c. unfold checked_inputs in Inputs.
  apply andb_true_iff in Inputs as [Shape Rows].
  destruct (shape_entry _ _ _ _ Shape Member) as [Live Ready].
  pose proof (proj1 (forallb_forall _ _) Rows x Member) as Build.
  split;[intros p o;exact (plan_post c p o Live Ready Build)|].
  intros f p o. exact (plan_post (scheduled_call c f) p o Live (resupply c f Ready) Build).
Qed.

Theorem recorded_stages : forall xs after final cap x,
  checked_inputs xs after final = true -> check_series xs after final cap = true ->
  In x xs ->
  let c := request_call x in
  trace_intact x /\ entry_post c Captured (call_outcome x) /\
  forall d, cap <= d -> source_check c d (before c) = Some (call_outcome x).
Proof.
  intros * Inputs Hit Member c.
  destruct (proj2 (proj2 (checked_series_response _ _ _ _ Hit)) x Member)
    as (Intact & _ & Computes & _).
  split;[exact Intact|]. split.
  - exact (proj1 (input_execution _ _ _ _ Inputs Member) Captured _
      (ex_intro _ cap Computes)).
  - intros d Later. change (execute_from_bytes Captured c d (before c) = Some (call_outcome x)).
    rewrite plan_exact. exact (Computes d Later).
Qed.
