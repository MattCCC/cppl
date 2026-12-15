(* Relational, observation-preserving closure above NativeStatementSimulation.
   Unlike reaches (deterministic, unlabelled), this permits nondeterminism,
   external effects and many-to-one steps. An empty trace is silent, not a
   successful result. No restriction is placed on the source step relation. *)
From Stdlib Require Import List Arith Lia Wellfounded Arith.Wf_nat.
From CppL Require NativeStatementSimulation.
Import ListNotations.

Module TraceRefinement.
Definition transition (S E : Type) := S -> list E -> S -> Prop.
Inductive trace {S E} (step : transition S E) : S -> list E -> S -> Prop :=
| trace_nil : forall s, trace step s [] s
| trace_cons : forall s t u a b,
    step s a t -> trace step t b u -> trace step s (a ++ b) u.
Arguments trace_nil {S E step} _.
Arguments trace_cons {S E step} _ _ _ _ _ _ _.

Lemma trace_one {S E} (step : transition S E) s a t :
  step s a t -> trace step s a t.
Proof.
  intro H. rewrite <- (app_nil_r a). eapply trace_cons; [exact H|constructor].
Qed.
Lemma trace_append {S E} (step : transition S E) s t u a b :
  trace step s a t -> trace step t b u -> trace step s (a ++ b) u.
Proof.
  intro H. revert u b. induction H as [s|s t v x y L R IH]; intros u b K.
  - exact K.
  - rewrite <- app_assoc. eapply trace_cons; [exact L|apply IH; exact K].
Qed.
Lemma trace_invariant {S E} (step : transition S E) (I : S -> Prop) :
  (forall s a t, I s -> step s a t -> I t) ->
  forall s a t, trace step s a t -> I s -> I t.
Proof.
  intros H s a t R. induction R as [s|s t u a b L R IH]; intro J; [exact J|].
  apply IH. eapply H; eauto.
Qed.
Definition silent_step {S E} (step : S -> option S) : transition S E :=
  fun s a t => a = [] /\ step s = Some t.
Theorem native_reaches_trace {S E} (step : S -> option S) s t :
  NativeStatementSimulation.reaches step s t -> trace (@silent_step S E step) s [] t.
Proof.
  intro H. induction H as [s|s t u H R IH].
  - constructor.
  - change (trace (@silent_step S E step) s ([] ++ []) u).
    eapply trace_cons; [split; [reflexivity|exact H]|exact IH].
Qed.
Theorem trace_native_reaches {S E} (step : S -> option S) s a t :
  trace (@silent_step S E step) s a t ->
  a = [] /\ NativeStatementSimulation.reaches step s t.
Proof.
  intro H. induction H as [s|s t u a b [A B] R [C D]].
  - split; [reflexivity|constructor].
  - subst. split; [reflexivity|]. econstructor; eauto.
Qed.

Definition relation_compose {A B C} (R : A -> B -> Prop) (Q : B -> C -> Prop) :=
  fun a c => exists b, R a b /\ Q b c.
Definition simulation {C A E} (cs : transition C E) (as_ : transition A E)
    (R : C -> A -> Prop) : Prop :=
  forall c a ev c', R c a -> cs c ev c' ->
  exists a', trace as_ a ev a' /\ R c' a'.
Theorem simulate_trace {C A E} (cs : transition C E) (as_ : transition A E) R :
  simulation cs as_ R -> forall c ev c', trace cs c ev c' ->
  forall a, R c a -> exists a', trace as_ a ev a' /\ R c' a'.
Proof.
  intros H c ev c' T. induction T as [c|c d f x y S T IH]; intros a R0.
  - exists a. split; [constructor|exact R0].
  - destruct (H c a x d R0 S) as [b [B Rb]].
    destruct (IH b Rb) as [e [D Re]]. exists e. split; [|exact Re].
    eapply trace_append; eauto.
Qed.
Theorem simulation_compose {C A B E} (cs : transition C E)
    (as_ : transition A E) (bs : transition B E) R Q :
  simulation cs as_ R -> simulation as_ bs Q ->
  simulation cs bs (relation_compose R Q).
Proof.
  intros H K c b ev c' [a [R0 Q0]] S.
  destruct (H c a ev c' R0 S) as [a' [T R1]].
  destruct (simulate_trace as_ bs Q K a ev a' T b Q0) as [b' [U Q1]].
  exists b'. split; [exact U|exists a'; auto].
Qed.
Lemma simulation_identity {S E} (step : transition S E) :
  simulation step step (@eq S).
Proof. intros s t ev u <- H. exists u. split; [now apply trace_one|reflexivity]. Qed.
Definition backward_simulation {C A E} (cs : transition C E) (as_ : transition A E) R :=
  simulation as_ cs (fun a c => R c a).
Theorem backward_trace {C A E} (cs : transition C E) (as_ : transition A E) R :
  backward_simulation cs as_ R -> forall a ev a', trace as_ a ev a' ->
  forall c, R c a -> exists c', trace cs c ev c' /\ R c' a'.
Proof. intros H. exact (simulate_trace as_ cs (fun a c => R c a) H). Qed.

(* The outcome predicate is independent of the transition system. Terminal
   reflection is not entailed by step simulation (zero-step matches exist). *)
Record execution_refinement {C A E I O} (cs : transition C E) (as_ : transition A E)
    (ci : I -> C -> Prop) (ai : I -> A -> Prop)
    (co : C -> O -> Prop) (ao : A -> O -> Prop) := {
  state_relation : C -> A -> Prop;
  initial_match : forall i c, ci i c -> exists a, ai i a /\ state_relation c a;
  step_match : simulation cs as_ state_relation;
  final_match : forall c a o, state_relation c a -> co c o -> ao a o
}.
Definition executes {S E I O} (step : transition S E)
    (init : I -> S -> Prop) (final : S -> O -> Prop) i ev o :=
  exists s t, init i s /\ trace step s ev t /\ final t o.
Theorem refine_execution {C A E I O} (cs : transition C E) (as_ : transition A E)
    (ci : I -> C -> Prop) (ai : I -> A -> Prop) (co : C -> O -> Prop) (ao : A -> O -> Prop)
    (r : execution_refinement cs as_ ci ai co ao) i ev o :
  executes cs ci co i ev o -> executes as_ ai ao i ev o.
Proof.
  destruct r as [R Start Step Stop]. intros [c [d [Init [Run Last]]]].
  destruct (Start i c Init) as [a [AI RA]].
  destruct (simulate_trace cs as_ R Step c ev d Run a RA) as [b [T RB]].
  exists a,b. repeat split; eauto.
Qed.
Theorem refine_compose {C A B E I O} (cs : transition C E) (as_ : transition A E)
    (bs : transition B E) (ci : I -> C -> Prop) (ai : I -> A -> Prop) (bi : I -> B -> Prop)
    (co : C -> O -> Prop) (ao : A -> O -> Prop) (bo : B -> O -> Prop) :
  execution_refinement cs as_ ci ai co ao ->
  execution_refinement as_ bs ai bi ao bo -> execution_refinement cs bs ci bi co bo.
Proof.
  intros [R RI RS RF] [Q QI QS QF]. refine {| state_relation := relation_compose R Q |}.
  - intros i c H. destruct (RI i c H) as [a [Ha X]].
    destruct (QI i a Ha) as [b [Hb Y]]. exists b. split; [exact Hb|exists a; auto].
  - exact (simulation_compose cs as_ bs R Q RS QS).
  - intros c b o [a [X Y]] H. eapply QF; [exact Y|eapply RF; eauto].
Qed.

(* Explicit totality proof: progress must hold on every reachable valid state;
   a decrease on *every* step excludes infinite silent stuttering as well. *)
Theorem ranked_completion {S E} (step : transition S E) (I done : S -> Prop)
    (rank : S -> nat) :
  (forall s, I s -> done s \/ exists ev t, step s ev t) ->
  (forall s ev t, I s -> step s ev t -> I t /\ rank t < rank s) ->
  forall s, I s -> exists ev t, trace step s ev t /\ done t.
Proof.
  intros Progress Decrease s.
  remember (rank s) as n eqn:N. revert s N.
  induction n as [n IH] using lt_wf_ind; intros s N J.
  destruct (Progress s J) as [D|[ev [t T]]].
  - exists [],s. split; [constructor|exact D].
  - destruct (Decrease s ev t J T) as [K L].
    assert (Lt : rank t < n) by lia.
    destruct (IH (rank t) Lt t eq_refl K) as [es [u [R U]]].
    exists (ev ++ es),u. split; [econstructor; eauto|exact U].
Qed.
Theorem terminal_safety {S E I O} (step : transition S E)
    (init : I -> S -> Prop) (final : S -> O -> Prop) (inv : S -> Prop) (safe : O -> Prop) :
  (forall i s, init i s -> inv s) ->
  (forall s ev t, inv s -> step s ev t -> inv t) ->
  (forall s o, inv s -> final s o -> safe o) ->
  forall i ev o, executes step init final i ev o -> safe o.
Proof.
  intros Start Stable Last i ev o [s [t [A [B C]]]].
  eapply Last; [eapply trace_invariant; [exact Stable|exact B|eauto]|exact C].
Qed.

(* Universal exclusion of infinite executions, not just existence of a
   terminating run. The indexed run is a witness; no choice is required. *)
Theorem rank_excludes_infinite {S E} (step : transition S E) (I : S -> Prop)
    (rank : S -> nat) (states : nat -> S) (events : nat -> list E) :
  I (states 0) ->
  (forall n, step (states n) (events n) (states (Datatypes.S n))) ->
  (forall s ev t, I s -> step s ev t -> I t /\ rank t < rank s) -> False.
Proof.
  intros Init Run Dec.
  assert (Bound : forall n, I (states n) /\ n + rank (states n) <= rank (states 0)).
  { intro n. induction n as [|n [J B]].
    - split; [exact Init|lia].
    - destruct (Dec _ _ _ J (Run n)) as [K L]. split; [exact K|lia]. }
  destruct (Bound (Datatypes.S (rank (states 0)))) as [_ B]. lia.
Qed.
End TraceRefinement.
