(* Traces keep the request at each position. The tag and image are
   those of the actual request. Interpreter clock changes are threaded
   through returns and exceptions, independently of later choices. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage NativeKernelRequestBatch.
Import ListNotations.
Local Open Scope nat_scope.

Section Batch.
Context {P : Type}.
Variable run : P -> call -> exec rv.

Inductive record_batch : state -> list (request P) -> list invocation -> state -> Prop :=
| RecordEmpty s : record_batch s [] [] s
| RecordNext s q o qs events t :
    ready s q ->
    request_end run s q o ->
    stack_exit (at_store (input q) s) (layout q) o ->
    record_batch (exit_state s o) qs events t ->
    record_batch s (q::qs) ((at_store (input q) s,o)::events) t.

Lemma record_end : forall s qs events t,
  record_batch s qs events t -> batch_end run qs s events t.
Proof.
  intros * Run. induction Run as [s|s q o qs events t Check [d First] Exit Tail [j Last]].
  - exists 0. intros. reflexivity.
  - exists (d+j). intros k Large. cbn [run_batch].
    rewrite First, Last by lia. reflexivity.
Qed.

Lemma batch_memory : forall s qs events t,
  record_batch s qs events t ->
  memory t = memory s /\ next s <= next t /\ Forall event_safe events.
Proof.
  intros * Run. induction Run as [s|s q o qs events t Check End Exit Tail [Store [Time Safe]]].
  - repeat split; auto.
  - destruct Exit as [Event [[Clock _] [Keep _]]]. cbn [at_store before] in Keep, Clock.
    split; [exact (eq_trans Store Keep)|]. split; [exact (Nat.le_trans _ _ _ Clock Time)|now constructor].
Qed.

Theorem batch_event : forall s qs events t j q,
  record_batch s qs events t -> nth_error qs j = Some q ->
  exists here o, nth_error events j = Some (at_store (input q) here,o) /\
    memory here = memory s /\ next s <= next here /\ next here <= next t /\
    ready here q /\ request_end run here q o /\
    stack_exit (at_store (input q) here) (layout q) o.
Proof.
  intros * Run. revert j q.
  induction Run as [s|s first out qs events t Check End Exit Tail IH]; intros [|j] q Read; try discriminate.
  - injection Read as <-. exists s,out.
    destruct (batch_memory _ _ _ _ Tail) as [_ [Later _]].
    pose proof (proj1 (proj1 (proj2 Exit))) as Clock. cbn [at_store before] in Clock.
    split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. auto.
  - destruct (IH _ _ Read) as (here & o & At & Store & Since & Until & Rest).
    destruct Exit as [_ [[Clock _] [Keep _]]]. cbn [at_store before] in Keep, Clock.
    exists here,o. split; [exact At|]. split; [exact (eq_trans Store Keep)|].
    split; [exact (Nat.le_trans _ _ _ Clock Since)|auto].
Qed.

Lemma batch_expired : forall s qs events t p,
  record_batch s qs events t -> expired s p -> expired t p.
Proof.
  intros * Run Old. induction Run as [s|s q o qs events t Check End Exit Tail IH].
  - exact Old.
  - apply IH. exact (expired_later _ _ _ (proj1 (proj2 Exit)) Old).
Qed.

Definition completes := forall c im, check_caller c im (before c) = true ->
  forall plan, exists o, ends (run plan c) (before c) o /\ stack_exit c im o.

Theorem batch_total : completes -> forall qs s, Forall (ready s) qs ->
  exists events t, record_batch s qs events t.
Proof.
  intros Total qs. induction qs as [|q qs IH]; intros s Valid.
  - exists [],s. constructor.
  - inversion Valid as [|? ? Check More]; subst.
    destruct (Total _ _ (proj1 (ready_at_store _ _ _) Check) (choice q)) as [o [End Exit]].
    pose proof Exit as [_ [[Clock _] [Keep _]]]. cbn [at_store before] in Keep, Clock.
    destruct (IH _ (batch_later _ _ _ _ Keep Clock More)) as [events [t Rest]].
    exists ((at_store (input q) s,o)::events),t. now constructor.
Qed.

Theorem checked_completion : completes -> forall qs s,
  batch_valid s qs = true <->
  exists events t k, forall d, k <= d -> checked_batch run qs d s = Some (events,t).
Proof.
  intros Total qs s. split.
  - intros Valid. destruct (batch_total Total qs s (proj1 (batch_exact _ _ _) Valid))
      as (events & t & Trace). destruct (record_end _ _ _ _ Trace) as [k Run].
    exists events,t,k. intros d Large. unfold checked_batch. rewrite Valid. now apply Run.
  - intros (events & t & k & All). apply batch_exact.
    exact (proj1 (proj1 (checked_batch_exact _ _ _ _ _ _) (All k (le_n k)))).
Qed.

Theorem batch_reconstruct : completes -> forall qs s events t,
  (exists k, forall d, k <= d -> checked_batch run qs d s = Some (events,t)) ->
  record_batch s qs events t.
Proof.
  intros Total qs s events t [k All].
  pose proof (proj1 (proj1 (checked_batch_exact _ _ _ _ _ _) (All k (le_n k)))) as Valid.
  destruct (batch_total Total _ _ Valid) as (first & u & Trace).
  assert (Run : batch_end run qs s events t).
  { exists k. intros d Large.
    exact (proj2 (proj1 (checked_batch_exact _ _ _ _ _ _) (All d Large))). }
  destruct (unique_batch _ _ _ _ _ _ _ Run (record_end _ _ _ _ Trace)) as [-> ->]. exact Trace.
Qed.
End Batch.
