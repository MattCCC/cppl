(* The observed values determine the model inputs at publication.
   This includes the revision
   and all certificate data, even when two calls use different places. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import Syntax Semantics Linear NativeExecution NativeCxxValue NativeCxxMachine
  NativeKernelEncoding NativeBoundedContext KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelArgumentOwners NativeKernelUniversalPublication
  NativeKernelMemoryEntry NativeKernelLifetimeCapture NativeKernelSeriesCertificate
  NativeKernelStackEvidenceSeries NativeKernelOutputPathTruth NativeKernelSourceSeries
  NativeKernelInputIdentity NativeKernelStackTruth NativeKernelAllocationReplay
  NativeKernelStackGuards NativeKernelOutputExpressionTruth.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque source_check enc_prop.

Definition identified_inputs c s :=
  read_inputs c s = Some (encoded_inputs c) /\
  forall d, read_inputs c s = Some (encoded_inputs d) <-> inputs_of c = inputs_of d.

Lemma inputs_identified : forall c s, supplied c -> memory s = memory (before c) ->
  identified_inputs c s.
Proof.
  intros c s Ready Same. pose proof (inputs_read _ _ Ready Same) as Hit.
  split;[exact Hit|]. intros d. rewrite Hit. split.
  - intro Eq. apply encoded_inputs_unique. exact (f_equal (fun o => match o with
      | Some v => v | None => encoded_inputs c end) Eq).
  - unfold inputs_of,encoded_inputs. intro Eq.
    injection Eq as Ds Rev Goal Evidence Limits. now rewrite Ds,Rev,Goal,Evidence,Limits.
Qed.

Theorem snapshot_identity : forall xs after final x,
  snapshot_shape xs after final = true -> In x xs ->
  let c := request_call x in
  identified_inputs c (before c) /\
  forall o, (exists d, source_check c d (before c) = Some o) \/ checked_run c o ->
    identified_inputs c (exit_state (before c) o).
Proof.
  intros * Shape Member c.
  pose proof (proj2 (shape_entry _ _ _ _ Shape Member)) as Ready.
  split;[exact (inputs_identified c _ Ready eq_refl)|].
  intros o Run.
  destruct (proj2 (proj1 (snapshot_execution _ _ _ _ Shape Member)) o Run)
    as (_ & _ & _ & _ & Keep & _).
  exact (inputs_identified c _ Ready (proj1 Keep)).
Qed.

Definition observed_publication c t r v both :=
  identified_inputs c (before c) /\ identified_inputs c t /\
  exists C, bounded_context (rows_of (definitions c)) = Some C /\
    publication_result (with_context c C) t r v both /\
    forall d, read_inputs c t = Some (encoded_inputs d) ->
      bounded_context (rows_of (definitions d)) = Some C /\
      r = acceptance_value d /\ v = enc_prop (goal d) /\
      exists P k, model_accepts (with_context d C) P /\
        evidence d = native_of_evid k /\ replay_truth d P k /\
        forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.

Lemma identify_result : forall c t r v both C,
  identified_inputs c (before c) -> identified_inputs c t ->
  bounded_context (rows_of (definitions c)) = Some C ->
  publication_result (with_context c C) t r v both ->
  observed_publication c t r v both.
Proof.
  intros * Start End Built Pub.
  split;[exact Start|]. split;[exact End|]. exists C. split;[exact Built|].
  split;[exact Pub|]. intros d Match.
  pose proof (proj1 (proj2 End d) Match) as Eq.
  unfold inputs_of in Eq. injection Eq as Ds Rev Goal Evidence Limits.
  destruct Pub as (Result & Value & _ & P & k & ts & Q & e & _ & Accept & Ev & Replay & _ & _ & _ & Truth).
  split;[now rewrite <- Ds|].
  split;[unfold acceptance_value;rewrite <- Goal,<- Rev;exact Result|].
  split;[rewrite <- Goal;exact Value|]. exists P,k. split.
  2: { split;[rewrite <- Evidence;exact Ev|]. split;[|exact Truth].
       unfold replay_truth. rewrite <- Ds,<- Limits. exact Replay. }
  unfold model_accepts. cbn [with_context goal evidence model_context].
  rewrite <- Goal,<- Evidence. exact Accept.
Qed.

Theorem identified_publication : forall xs after final cap x t r v,
  checked_inputs xs after final = true -> check_series xs after final cap = true ->
  In x xs -> call_outcome x = Returned t r -> verdict_of r = Publishes v ->
  let c := request_call x in
  observed_publication c t r v true.
Proof.
  intros * Inputs Series Member Outcome Verdict c.
  destruct (series_publication _ _ _ _ _ _ _ _ Inputs Series Member Outcome Verdict)
    as (_ & Run & C & Built & Pub).
  unfold checked_inputs in Inputs. apply andb_true_iff in Inputs as [Shape _].
  destruct (snapshot_identity _ _ _ _ Shape Member) as [Start End].
  specialize (End (Returned t r) (or_introl (ex_intro _ cap (Run cap (le_n cap))))).
  exact (identify_result _ _ _ _ _ _ Start End Built Pub).
Qed.

(* Replacing only the logical context cannot change any executable
   argument or the choice of operand order. *)
Lemma context_run : forall c C o, checked_run c o -> checked_run (with_context c C) o.
Proof.
  intros c C o Run. destruct Run as [d Hit|p a b e q i j k l Hit|m p a b e q i j k l Hit].
  - exact (SourceDepth (with_context c C) o d Hit).
  - exact (SelectedEnd (with_context c C) o p a b e q i j k l Hit).
  - exact (SystemEnd (with_context c C) o m p a b e q i j k l Hit).
Qed.

Theorem scheduled_publication : forall xs after final x f t r v both,
  checked_inputs xs after final = true -> In x xs ->
  let c := scheduled_call (request_call x) f in
  publication_at c t r v both -> observed_publication c t r v both.
Proof.
  intros * Inputs Member c Event.
  destruct (checked_inputs_execute _ _ _ _ Inputs Member) as (C & Built & _ & _ & Call & _).
  apply split_call in Call as [Ready Context].
  assert (Call : callable (with_context c C)).
  { apply split_call. exact (conj (resupply _ f Ready) Context). }
  assert (Both : publication_at (with_context c C) t r v both /\ checked_run c (Returned t r)).
  { destruct Event as [d Run V|Run V].
    - exact (conj (InSource (with_context c C) t r v d Run V) (SourceDepth _ _ d Run)).
    - exact (conj (InSchedule (with_context c C) t r v (context_run c C _ Run) V) Run). }
  destruct Both as [Pub Run].
  pose proof (proj2 (proj2 (proj2 (execute_callable _ Call))) _ _ _ _ Pub) as Result.
  assert (Supply : supplied c) by exact (resupply (request_call x) f Ready).
  pose proof (proj1 (proj1 (proj1 (run_safe _ _ Supply Run)))) as Same.
  exact (identify_result c t r v both C (inputs_identified c (before c) Supply eq_refl)
    (inputs_identified c t Supply Same) Built Result).
Qed.
