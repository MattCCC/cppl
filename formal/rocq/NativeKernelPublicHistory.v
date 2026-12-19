(* Public calls interleaved with caller actions.  Each event records
   the actual input and outcome. No safety test is part of the trace.
   A source call may be observed at any depth returning an outcome. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelUniversalPublication NativeKernelLivePublication
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners NativeKernelMemoryEntry.
Import ListNotations.
Local Open Scope nat_scope.

Definition invocation := (call * outcome state rv)%type.

Inductive calls : state -> list invocation -> state -> Prop :=
| Stop s t : history s t -> calls s [] t
| Invoke s c o owners events t :
    history s (before c) -> backed c owners -> checked_run c o ->
    calls (exit_state (before c) o) events t -> calls s ((c,o) :: events) t.

Definition event_safe (event : invocation) :=
  let '(c,o) := event in
  live (before c) /\ public_exit c o /\ o <> Undefined /\ o <> Terminated /\
  caller_intact c (exit_state (before c) o) /\
  (forall p, fetch (memory (exit_state (before c) o)) p = fetch (memory (before c)) p) /\
  (forall t r p, o = Returned t r -> verdict_of r = Publishes p -> publication c t r p) /\
  (forall d t e, public_entry c d (before c) = Some (Raised t e) -> failure_of (machine c) e).

Lemma check_event : forall c o owners,
  live (before c) -> backed c owners -> checked_run c o ->
  event_safe (c,o) /\ advances_store (before c) (exit_state (before c) o).
Proof.
  intros c o owners L Back Run.
  pose proof (from_owners _ _ L Back) as Supplied.
  destruct (run_safe _ _ Supplied Run) as [Safe [U T]].
  destruct (run_preserves _ _ L Supplied Run) as (Intact & Progress & Fetch & _).
  split; [|exact Progress]. split; [exact L|]. split; [exact Safe|].
  split; [exact U|]. split; [exact T|]. split; [exact Intact|]. split; [exact Fetch|].
  split.
  - intros t r p ->. exact (run_publication _ _ _ _ Supplied Run).
  - intros d t e Done. exact (proj2 (proj2 (finished_entry _ _ Supplied _ Done)) t e eq_refl).
Qed.

Theorem trace_progress : forall s events t,
  calls s events t -> live s ->
  advances_store s t /\ Forall event_safe events.
Proof.
  intros s events t Run. induction Run as [s t H|s c o owners events t Prefix Back R Tail IH]; intros L.
  - split; [now apply history_progress|constructor].
  - pose proof (history_progress _ _ Prefix L) as H.
    destruct (check_event _ _ _ (proj1 (proj2 H)) Back R) as [Safe Step].
    destruct (IH (proj1 (proj2 Step))) as [Rest Events].
    split; [exact (store_trans _ _ _ H (store_trans _ _ _ Step Rest))|now constructor].
Qed.

Theorem observed_call : forall n events t c o,
  calls (State [] n) events t -> In (c,o) events ->
  event_safe (c,o).
Proof.
  intros n events t c o Run Member.
  exact (proj1 (Forall_forall _ _) (proj2 (trace_progress _ _ _ Run I)) _ Member).
Qed.

Theorem trace_publication : forall n events after c t r p C,
  calls (State [] n) events after -> In (c,Returned t r) events ->
  verdict_of r = Publishes p -> context_of (definitions c) C ->
  r = acceptance_value c /\ p = enc_prop (goal c) /\
  exists P k, goal c = native_of_prop P /\ evidence c = native_of_evid k /\
    (exists l, forall l', l <= l' ->
      kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
    forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros n events after c t r p C Run Member Verdict Context.
  destruct (observed_call _ _ _ _ _ Run Member) as (_ & _ & _ & _ & _ & _ & Publish & _).
  destruct (Publish t r p eq_refl Verdict) as (_ & Value & Goal & P & k & A & B & Accept).
  split; [exact Value|]. split; [exact Goal|]. exists P,k.
  split; [exact A|]. split; [exact B|exact (Accept C Context)].
Qed.

Theorem trace_preserves_expiry : forall s events t p,
  live s -> calls s events t -> expired s p ->
  expired t p /\ fetch (memory t) p = None /\
    forall b v, assign b (memory t) p v = None.
Proof.
  intros s events t p L Run Old.
  pose proof (expired_later _ _ _ (proj1 (trace_progress _ _ _ Run L)) Old) as Later.
  exact (conj Later (expired_unreadable _ _ Later)).
Qed.

(* Select any contiguous subtrace. A later call can have a different
   platform, schedule, set of owners and mathematical context. *)
Lemma split_trace : forall front tail s t, calls s (front ++ tail) t ->
  exists middle, calls s front middle /\ calls middle tail t.
Proof.
  induction front as [|[c o] front IH]; intros tail s t Run.
  - exists s. split; [constructor; constructor|exact Run].
  - inversion Run as [|? ? ? owners ? ? Prefix Back Done Later]; subst.
    destruct (IH _ _ _ Later) as [middle [First Last]].
    exists middle. split; [econstructor; eassumption|exact Last].
Qed.

Theorem trace_clock : forall n front c o tail t,
  calls (State [] n) (front ++ (c,o) :: tail) t ->
  advances_store (State [] n) (before c) /\
  advances_store (before c) (exit_state (before c) o) /\
  advances_store (exit_state (before c) o) t.
Proof.
  intros n front c o tail t Run.
  destruct (split_trace _ _ _ _ Run) as (m & First & Rest).
  pose proof (proj1 (trace_progress _ _ _ First I)) as A.
  inversion Rest as [|? ? ? owners ? ? Prefix Back Done Later]; subst.
  pose proof (history_progress _ _ Prefix (proj1 (proj2 A))) as B.
  pose proof (proj2 (check_event _ _ _ (proj1 (proj2 B)) Back Done)) as Step.
  split; [exact (store_trans _ _ _ A B)|]. split; [exact Step|].
  exact (proj1 (trace_progress _ _ _ Later (proj1 (proj2 Step)))).
Qed.

Theorem no_later_reuse : forall n front c o tail t a,
  calls (State [] n) (front ++ (c,o) :: tail) t ->
  a < next (before c) -> lookup a (memory (before c)) = None ->
  lookup a (memory t) = None.
Proof.
  intros n front c o tail t a Run.
  destruct (trace_clock _ _ _ _ _ _ Run) as [_ [Here Rest]].
  exact (retired_forever _ _ _ (store_trans _ _ _ Here Rest)).
Qed.
