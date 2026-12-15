(* Semantic compatibility is a theorem, not an ordering of release numbers.
   Reuse old theorems only on the embedded old domain. New constructs require
   their own local proofs and are not covered by an old theorem automatically. *)
From Stdlib Require Import List Arith Bool.
From CppL Require Import RefinementTrace.
Import ListNotations.
Import TraceRefinement.
Module VersionsRefinement.
Record semantic_version := { major : nat; minor : nat; revision : nat }.
Definition version_eqb a b := Nat.eqb (major a) (major b) &&
  Nat.eqb (minor a) (minor b) && Nat.eqb (revision a) (revision b).
Lemma version_eqb_exact : forall a b, version_eqb a b = true <-> a = b.
Proof.
  intros [a b c] [d e f]. unfold version_eqb; cbn. repeat rewrite andb_true_iff.
  repeat rewrite Nat.eqb_eq. split; [intros [[? ?] ?]; subst; reflexivity|intro H; inversion H; auto].
Qed.
Section Versions.
Context {Old New E I O : Type}.
Variable old : transition Old E.
Variable new : transition New E.
Variable oi : I -> Old -> Prop.
Variable ni : I -> New -> Prop.
Variable ofinal : Old -> O -> Prop.
Variable nfinal : New -> O -> Prop.
Variable old_input : I -> Prop.
Definition restrict {S} (init : I -> S -> Prop) := fun i s => old_input i /\ init i s.
Definition conservative_extension :=
  (execution_refinement old new (restrict oi) (restrict ni) ofinal nfinal *
  execution_refinement new old (restrict ni) (restrict oi) nfinal ofinal)%type.
Theorem conservative_behavior_exact : conservative_extension -> forall i ev o,
  executes old (restrict oi) ofinal i ev o <-> executes new (restrict ni) nfinal i ev o.
Proof.
  intros [F B] i ev o. split; intro H.
  - exact (refine_execution old new (restrict oi) (restrict ni) ofinal nfinal F i ev o H).
  - exact (refine_execution new old (restrict ni) (restrict oi) nfinal ofinal B i ev o H).
Qed.
Theorem compatible_reuses_safety : conservative_extension -> forall (safe : I -> list E -> O -> Prop),
  (forall i ev o, executes old (restrict oi) ofinal i ev o -> safe i ev o) ->
  forall i ev o, executes new (restrict ni) nfinal i ev o -> safe i ev o.
Proof. intros C safe H i ev o R. apply H. apply (proj2 (conservative_behavior_exact C i ev o)). exact R. Qed.
(* Refinement-only upgrades may restrict behaviors. They transfer safety,
   but do not imply backwards compatibility or preservation of progress. *)
Theorem restricted_upgrade_safety :
  execution_refinement new old (restrict ni) (restrict oi) nfinal ofinal ->
  forall (safe : I -> list E -> O -> Prop),
  (forall i ev o, executes old (restrict oi) ofinal i ev o -> safe i ev o) ->
  forall i ev o, executes new (restrict ni) nfinal i ev o -> safe i ev o.
Proof. intros R safe H i ev o T. apply H. exact (refine_execution new old (restrict ni) (restrict oi) nfinal ofinal R i ev o T). Qed.
End Versions.

(* Open extension of a transition algebra, without altering old syntax or
   old semantic judgments. On the old domain each additional rule must be
   justified by a trace of old rules, or be shown unreachable. *)
Section RuleExtension.
Context {S E : Type}.
Variable base extra : transition S E.
Variable invariant : S -> Prop.
Definition extended : transition S E := fun s ev t => base s ev t \/ extra s ev t.
Theorem base_embeds : simulation base extended (@eq S).
Proof. intros s t ev u <- H. exists u. split; [apply trace_one; now left|reflexivity]. Qed.
Theorem extra_rules_conservative :
  (forall s ev t, invariant s -> base s ev t -> invariant t) ->
  (forall s ev t, invariant s -> extra s ev t -> trace base s ev t /\ invariant t) ->
  simulation extended base (fun s t => s = t /\ invariant s).
Proof.
  intros Stable New s t ev u [Eq I] [B|X]; subst t.
  - exists u. split; [now apply trace_one|split; [reflexivity|eapply Stable; eauto]].
  - destruct (New s ev u I X) as [R J]. exists u. auto.
Qed.
Theorem extra_unreachable_conservative :
  (forall s ev t, invariant s -> base s ev t -> invariant t) ->
  (forall s ev t, invariant s -> ~ extra s ev t) ->
  simulation extended base (fun s t => s = t /\ invariant s).
Proof.
  intros Stable X. apply extra_rules_conservative; [exact Stable|].
  intros s ev t J K. exfalso. exact (X s ev t J K).
Qed.
End RuleExtension.

(* Version chains preserve exact observations by composing both directions.
   No notion of major/minor number is used to establish a proof. *)
Theorem compatibility_chain {A B C E I O}
    (a : transition A E) (b : transition B E) (c : transition C E)
    (ai : I -> A -> Prop) (bi : I -> B -> Prop) (ci : I -> C -> Prop)
    (af : A -> O -> Prop) (bf : B -> O -> Prop) (cf : C -> O -> Prop) :
  execution_refinement a b ai bi af bf -> execution_refinement b a bi ai bf af ->
  execution_refinement b c bi ci bf cf -> execution_refinement c b ci bi cf bf ->
  (execution_refinement a c ai ci af cf * execution_refinement c a ci ai cf af)%type.
Proof. intros H K L M. split; eapply refine_compose; eauto. Qed.

(* Tag each semantics with its own explicit version. This record never
   derives compatibility from version numbers; the relation below carries
   both proof directions for exactly the selected old input domain. *)
Record release (S E I O : Type) := {
  release_version : semantic_version;
  release_step : transition S E;
  release_init : I -> S -> Prop;
  release_final : S -> O -> Prop
}.
Arguments release_step {S E I O} _.
Arguments release_init {S E I O} _.
Arguments release_final {S E I O} _.
Definition release_compatible {S T E I O} (old : release S E I O) (new : release T E I O)
    (domain : I -> Prop) :=
  conservative_extension (release_step old) (release_step new)
    (release_init old) (release_init new) (release_final old) (release_final new) domain.
Definition release_guarantee {S E I O} (r : release S E I O) (domain : I -> Prop)
    (safe : I -> list E -> O -> Prop) :=
  forall i ev o, domain i -> executes (release_step r) (release_init r) (release_final r) i ev o -> safe i ev o.
Theorem release_reuses_guarantee {S T E I O} (old : release S E I O) (new : release T E I O)
    (domain : I -> Prop) safe :
  release_compatible old new domain -> release_guarantee old domain safe -> release_guarantee new domain safe.
Proof.
  intros [F B] G i ev o D [s [t [Init [Run Last]]]].
  assert (Exec : executes (release_step new) (fun j u => domain j /\ release_init new j u)
      (release_final new) i ev o).
  { exists s,t. split; [split; assumption|auto]. }
  pose proof (refine_execution _ _ _ _ _ _ B i ev o Exec) as [a [b [[J A] [T0 Z]]]].
  apply (G i ev o J). exists a,b. auto.
Qed.
End VersionsRefinement.
