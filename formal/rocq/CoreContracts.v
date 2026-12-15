(* C++L 1.2.0: contracts for functions, dispatch, construction and lifetime.
   These are mathematical laws for verified C++ operations. Native virtual
   dispatch and C++ object-layout refinement still require separate evidence. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Section FunctionContract.
Context {Argument Return State : Type}.
Variables (precondition : State -> Argument -> Prop)
          (postcondition : State -> Argument -> State -> Return -> Prop).

Definition valid_function (function : State -> Argument -> State * Return) : Prop :=
  forall entry argument, precondition entry argument ->
    let '(exit_state, result) := function entry argument in
    postcondition entry argument exit_state result.

Theorem valid_function_application : forall function entry argument,
    valid_function function -> precondition entry argument ->
    postcondition entry argument (fst (function entry argument)) (snd (function entry argument)).
Proof.
  intros function entry argument Valid Pre.
  unfold valid_function in Valid.
  specialize (Valid entry argument Pre).
  destruct (function entry argument) as [exit_state result]. exact Valid.
Qed.
End FunctionContract.

Section VirtualOverride.
Context {Argument Return State : Type}.
Variables (base_pre derived_pre : State -> Argument -> Prop)
          (base_post derived_post : State -> Argument -> State -> Return -> Prop).

Definition accepts_base_calls : Prop :=
  forall entry arg, base_pre entry arg -> derived_pre entry arg.

Definition fulfills_base_promises : Prop :=
  forall entry arg exit result,
    base_pre entry arg -> derived_post entry arg exit result ->
    base_post entry arg exit result.

Theorem override_substitutable : forall implementation,
    accepts_base_calls -> fulfills_base_promises ->
    valid_function derived_pre derived_post implementation ->
    valid_function base_pre base_post implementation.
Proof.
  intros implementation Accepts Fulfills Valid entry argument BasePre.
  destruct (implementation entry argument) as [exit_state result] eqn:E; simpl.
  apply (Fulfills entry argument exit_state result BasePre).
  specialize (Valid entry argument (Accepts entry argument BasePre)).
  rewrite E in Valid. exact Valid.
Qed.

Theorem override_cannot_strengthen_precondition :
    accepts_base_calls -> forall s a, base_pre s a -> derived_pre s a.
Proof. exact (fun H => H). Qed.
End VirtualOverride.

Inductive lifetime_state : Type :=
| Unallocated | StorageAllocated | Constructing | Live | Destroying | Dead.

Inductive lifetime_transition : lifetime_state -> lifetime_state -> Prop :=
| allocate : lifetime_transition Unallocated StorageAllocated
| constructor_begin : lifetime_transition StorageAllocated Constructing
| constructor_commit : lifetime_transition Constructing Live
| constructor_rollback : lifetime_transition Constructing Dead
| destructor_begin : lifetime_transition Live Destroying
| destructor_end : lifetime_transition Destroying Dead.

Inductive lifetime_trace : lifetime_state -> lifetime_state -> Prop :=
| trace_empty : forall s, lifetime_trace s s
| trace_step : forall a b c,
    lifetime_transition a b -> lifetime_trace b c -> lifetime_trace a c.

Definition may_dereference (s : lifetime_state) : bool :=
  match s with Live => true | _ => false end.

Definition may_destroy (s : lifetime_state) : bool :=
  match s with Live => true | _ => false end.

Theorem dereference_only_live : forall s,
    may_dereference s = true -> s = Live.
Proof. destruct s; simpl; intros H; try discriminate; reflexivity. Qed.

Theorem destroyed_not_dereferenceable :
    may_dereference Dead = false.
Proof. reflexivity. Qed.

Theorem not_live_during_construction :
    may_dereference Constructing = false.
Proof. reflexivity. Qed.

Theorem not_live_during_destruction :
    may_dereference Destroying = false.
Proof. reflexivity. Qed.

Theorem may_destroy_only_live : forall s,
    may_destroy s = true -> s = Live.
Proof. destruct s; simpl; intros H; try discriminate; reflexivity. Qed.

Record reference : Type := {
  reference_object : nat;
  reference_generation : nat;
  reference_exclusive : bool;
}.

Record object_state : Type := {
  object_identity : nat;
  object_generation : nat;
  object_lifetime : lifetime_state;
}.

Definition reference_valid (ref : reference) (object : object_state) : bool :=
  Nat.eqb (reference_object ref) (object_identity object) &&
  Nat.eqb (reference_generation ref) (object_generation object) &&
  may_dereference (object_lifetime object).

Definition exclusive_write_valid (ref : reference) (object : object_state) : bool :=
  reference_valid ref object && reference_exclusive ref.

Theorem reference_only_live : forall ref object,
    reference_valid ref object = true -> object_lifetime object = Live.
Proof.
  intros ref object H.
  unfold reference_valid in H.
  apply andb_true_iff in H as [_ IsLive].
  now apply dereference_only_live.
Qed.

Theorem reference_generation_matches : forall ref object,
    reference_valid ref object = true ->
    reference_generation ref = object_generation object.
Proof.
  intros ref object H. unfold reference_valid in H.
  apply andb_true_iff in H as [Prefix _].
  apply andb_true_iff in Prefix as [_ Matches].
  now apply Nat.eqb_eq in Matches.
Qed.

Theorem stale_reference_rejected : forall ref object,
    reference_generation ref <> object_generation object ->
    reference_valid ref object = false.
Proof.
  intros ref object Different. unfold reference_valid.
  destruct (Nat.eqb (reference_object ref) (object_identity object)); simpl.
  - destruct (Nat.eqb (reference_generation ref) (object_generation object)) eqn:E.
    + apply Nat.eqb_eq in E. contradiction.
    + reflexivity.
  - reflexivity.
Qed.

Theorem write_requires_exclusivity : forall ref object,
    exclusive_write_valid ref object = true -> reference_exclusive ref = true.
Proof.
  intros ref object H. unfold exclusive_write_valid in H.
  now apply andb_true_iff in H as [_ H].
Qed.

Theorem stale_write_rejected : forall ref object,
    reference_generation ref <> object_generation object ->
    exclusive_write_valid ref object = false.
Proof.
  intros ref object H. unfold exclusive_write_valid.
  now rewrite (stale_reference_rejected ref object H).
Qed.

Section Invariant.
Context {S A : Type}.
Variable inv : S -> Prop.
Variable run : S -> A -> S.
Definition preserves_invariant : Prop :=
  forall state arg, inv state -> inv (run state arg).
Theorem invariant_closed_under_two_calls : forall state a b,
    preserves_invariant -> inv state -> inv (run (run state a) b).
Proof.
  intros state a b Preserves Initial.
  apply Preserves. now apply Preserves.
Qed.
End Invariant.
Section InvariantTrace.
Context {State Argument : Type}.
Variable invariant : State -> Prop.
Variable transition : State -> Argument -> option State.
Variable pre : State -> Argument -> Prop.
Inductive checked_trace : State -> list Argument -> State -> Prop :=
| CheckedTraceNil : forall s, checked_trace s [] s
| CheckedTraceCons : forall s arg next args result,
    pre s arg -> transition s arg = Some next -> checked_trace next args result ->
    checked_trace s (arg :: args) result.
Hypothesis preserves : forall s arg next,
  invariant s -> pre s arg -> transition s arg = Some next -> invariant next.
Theorem checked_trace_preserves : forall start args result,
  checked_trace start args result -> invariant start -> invariant result.
Proof.
  intros start args result Trace. induction Trace; intros Inv; [exact Inv|].
  apply IHTrace. eapply preserves; eauto.
Qed.
End InvariantTrace.

Lemma reference_identity_matches : forall ref object,
  reference_valid ref object = true -> reference_object ref = object_identity object.
Proof.
  intros ref object H. unfold reference_valid in H.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
  now apply Nat.eqb_eq.
Qed.
Lemma reference_wrong_object_refused : forall ref object,
  reference_object ref <> object_identity object -> reference_valid ref object = false.
Proof.
  intros ref object NE. unfold reference_valid.
  apply Nat.eqb_neq in NE. now rewrite NE.
Qed.
Lemma dead_lifetime_terminal : forall s, lifetime_transition Dead s -> False.
Proof. intros s H. inversion H. Qed.
Lemma dead_trace_terminal : forall s, lifetime_trace Dead s -> s = Dead.
Proof. intros s H. inversion H; subst; [reflexivity|]. exfalso. eapply dead_lifetime_terminal; eauto. Qed.
Definition advance_lifetime (object : object_state) (next : lifetime_state) : object_state :=
  {| object_identity := object_identity object;
     object_generation := object_generation object;
     object_lifetime := next |}.

Definition reuse_storage (object : object_state) : option object_state :=
  match object_lifetime object with
  | Dead => Some {| object_identity := object_identity object;
                    object_generation := S (object_generation object);
                    object_lifetime := StorageAllocated |}
  | _ => None
  end.

Inductive object_step : object_state -> object_state -> Prop :=
| WithinGeneration : forall before next,
    lifetime_transition (object_lifetime before) next ->
    object_step before (advance_lifetime before next)
| ReuseGeneration : forall before after,
    reuse_storage before = Some after -> object_step before after.

Lemma object_step_identity : forall before after,
  object_step before after -> object_identity before = object_identity after.
Proof.
  intros before after H. destruct H as [before next L|before after R]; [reflexivity|].
  unfold reuse_storage in R. destruct (object_lifetime before); try discriminate.
  inversion R. reflexivity.
Qed.

Lemma object_step_generation_monotone : forall before after,
  object_step before after -> object_generation before <= object_generation after.
Proof.
  intros before after H. destruct H as [before next L|before after R]; [simpl; lia|].
  unfold reuse_storage in R. destruct (object_lifetime before); try discriminate.
  inversion R; simpl; lia.
Qed.

Lemma reuse_generation_strict : forall before after,
  reuse_storage before = Some after -> object_generation before < object_generation after.
Proof.
  intros before after R. unfold reuse_storage in R.
  destruct (object_lifetime before); try discriminate. inversion R; simpl; lia.
Qed.

Inductive object_trace : object_state -> object_state -> Prop :=
| ObjectTraceNil : forall object, object_trace object object
| ObjectTraceCons : forall before middle after,
    object_step before middle -> object_trace middle after -> object_trace before after.

Lemma object_trace_generation_monotone : forall before after,
  object_trace before after -> object_generation before <= object_generation after.
Proof.
  intros before after H. induction H as [object|before middle after Step Trace IH]; [lia|].
  pose proof (object_step_generation_monotone _ _ Step). lia.
Qed.

Theorem stale_reference_never_revives : forall ref before reused after,
  reference_generation ref = object_generation before ->
  reuse_storage before = Some reused -> object_trace reused after ->
  reference_valid ref after = false.
Proof.
  intros ref before reused after Ref Reuse Trace.
  pose proof (reuse_generation_strict _ _ Reuse).
  pose proof (object_trace_generation_monotone _ _ Trace).
  apply stale_reference_rejected. lia.
Qed.

Theorem stale_write_never_revives : forall ref before reused after,
  reference_generation ref = object_generation before ->
  reuse_storage before = Some reused -> object_trace reused after ->
  exclusive_write_valid ref after = false.
Proof.
  intros ref before reused after Ref Reuse Trace.
  unfold exclusive_write_valid. now rewrite (stale_reference_never_revives _ _ _ _ Ref Reuse Trace).
Qed.
Section EmbeddedReceiver.
Context {Value : Type}.
Definition receiver_state := nat -> Value.
Variable embedding : nat -> nat.
Definition project_receiver (s : receiver_state) : receiver_state :=
  fun leaf => s (embedding leaf).
Definition receiver_frame (writes : nat -> Prop) (before after : receiver_state) : Prop :=
  forall leaf, ~ writes leaf -> before leaf = after leaf.
Definition embedded_writes (writes : nat -> Prop) (leaf : nat) : Prop :=
  exists base, writes base /\ embedding base = leaf.
Hypothesis embedding_injective : forall a b, embedding a = embedding b -> a = b.

Theorem projected_frame : forall writes before after,
  receiver_frame (embedded_writes writes) before after ->
  receiver_frame writes (project_receiver before) (project_receiver after).
Proof.
  intros writes before after Frame leaf NoWrite. unfold project_receiver.
  apply Frame. intros [base [Writes Eq]].
  apply embedding_injective in Eq. subst base. contradiction.
Qed.

Theorem unmapped_receiver_unchanged : forall writes before after leaf,
  receiver_frame (embedded_writes writes) before after ->
  (forall base, embedding base <> leaf) -> before leaf = after leaf.
Proof.
  intros writes before after leaf Frame Unmapped. apply Frame.
  intros [base [_ Eq]]. now apply (Unmapped base).
Qed.

Theorem projected_call_substitution : forall (base_pre : receiver_state -> Prop)
  (base_post : receiver_state -> receiver_state -> Prop)
  (derived_pre : receiver_state -> Prop)
  (derived_post : receiver_state -> receiver_state -> Prop)
  (writes : nat -> Prop) before after,
  (forall s, base_pre (project_receiver s) -> derived_pre s) ->
  (forall s t, base_pre (project_receiver s) -> derived_post s t ->
     base_post (project_receiver s) (project_receiver t)) ->
  base_pre (project_receiver before) -> derived_post before after ->
  receiver_frame (embedded_writes writes) before after ->
  base_post (project_receiver before) (project_receiver after) /\
  receiver_frame writes (project_receiver before) (project_receiver after) /\
  (forall leaf, (forall base, embedding base <> leaf) -> before leaf = after leaf).
Proof.
  intros bp bq dp dq writes before after Pre Post Entry Exit Frame.
  split; [now apply Post|]. split.
  - now apply projected_frame.
  - intros leaf Unmapped. eapply unmapped_receiver_unchanged; eauto.
Qed.
End EmbeddedReceiver.
