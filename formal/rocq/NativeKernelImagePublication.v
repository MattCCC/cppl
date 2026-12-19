(* Compose actual field and storage observations with the public call.
   There is no model argument to the exit or resource guarantees.
   The logical context enters only when interpreting a publication. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelUniversalPublication NativeKernelLiveEntry NativeKernelLivePublication
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners NativeKernelMemoryEntry
  NativeKernelPublicHistory NativeKernelMemoryImage NativeKernelImageStorage NativeKernelObservedInputs.
Import ListNotations.
Local Open Scope nat_scope.

Theorem image_execution : forall n owners im c,
  history (State [] n) (before c) -> observed_inputs c owners im ->
  (exists o, ends (public_entry c) (before c) o /\ public_exit c o) /\
  (forall p q r s u v x y z,
    exists o, ends (live_check p q r s u v x y z c) (before c) o /\ public_exit c o) /\
  forall o, checked_run c o ->
    public_exit c o /\ o <> Undefined /\ o <> Terminated /\
    advances_store (before c) (exit_state (before c) o) /\
    inputs_at c owners (memory (exit_state (before c) o)) /\
    (forall p, expired (before c) p -> expired (exit_state (before c) o) p) /\
    forall t r p, o = Returned t r -> verdict_of r = Publishes p -> publication c t r p.
Proof.
  intros n owners im c Hist View. pose proof (observed_supply _ _ _ _ Hist View) as Supplied.
  split; [exact (captured_supplied _ Supplied)|]. split; [exact (live_supplied _ Supplied)|].
  intros o Run. destruct (run_safe _ _ Supplied Run) as [Safe [U T]].
  destruct (run_preserves _ _ (proj1 (caller_clock _ _ Hist)) Supplied Run) as (Keep & Step & _ & Old).
  split; [exact Safe|]. split; [exact U|]. split; [exact T|]. split; [exact Step|].
  split; [rewrite (proj1 Keep); exact (proj2 View)|]. split; [exact Old|].
  intros t r p ->. exact (run_publication _ _ _ _ Supplied Run).
Qed.

Theorem image_acceptance : forall n owners im c depth t r p C,
  history (State [] n) (before c) -> observed_inputs c owners im ->
  public_entry c depth (before c) = Some (Returned t r) ->
  verdict_of r = Publishes p -> context_of (definitions c) C ->
  r = acceptance_value c /\ p = enc_prop (goal c) /\
  exists P k, goal c = native_of_prop P /\ evidence c = native_of_evid k /\
    (exists l, forall l', l <= l' ->
      kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
    forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros n owners im c depth t r p C Hist View Run Verdict Context.
  destruct (run_publication _ _ _ _ (observed_supply _ _ _ _ Hist View)
    (SourceDepth _ _ _ Run) Verdict) as (_ & Value & Goal & P & k & A & B & Accept).
  split; [exact Value|]. split; [exact Goal|]. exists P,k.
  split; [exact A|]. split; [exact B|exact (Accept C Context)].
Qed.

(* Images can change between calls. No fixed layout or generation is
   carried across an arbitrary intervening sequence of caller actions. *)
Inductive observations : state -> list invocation -> state -> Prop :=
| Last s t : history s t -> observations s [] t
| Observe s c o owners im events t :
    history s (before c) -> observed_inputs c owners im -> checked_run c o ->
    observations (exit_state (before c) o) events t ->
    observations s ((c,o)::events) t.

Theorem observation_exact : forall s events t,
  observations s events t <-> calls s events t.
Proof.
  intros s events t. split; intros Seq.
  - induction Seq as [s t H|s c o owners im events t H View Run Tail IH].
    + now constructor.
    + eapply (Invoke _ _ _ owners); [exact H|apply inputs_exact; now exists im|exact Run|exact IH].
  - induction Seq as [s t H|s c o owners events t H Back Run Tail IH].
    + now constructor.
    + apply inputs_exact in Back as [im View]. eapply (Observe _ _ _ owners im); eassumption.
Qed.

Theorem observed_exits : forall n events t,
  observations (State [] n) events t ->
  advances_store (State [] n) t /\ Forall event_safe events.
Proof.
  intros n events t H. exact (trace_progress _ _ _ (proj1 (observation_exact _ _ _) H) I).
Qed.
