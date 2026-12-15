(* Translation validation for a supplied source semantics and a target
   semantics. The source transition relation MUST be defined independently
   of the translator and its validator. A finite site inventory is useful
   only with a proof that every actual source transition is covered. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import RefinementTrace.
Import ListNotations.
Import TraceRefinement.
Module TranslationRefinement.
Section Validation.
Context {C A E Site Witness : Type}.
Variable source_step : transition C E.
Variable target_step : transition A E.
Variable at_site : Site -> transition C E.
Variable inv : C -> Prop.
Variable relation : C -> A -> Prop.
Variable sites : list Site.
Variable check_site : Site -> Witness -> bool.
Variable evidence_for : Site -> option Witness.

Definition site_refines (site : Site) :=
  forall c a ev d, inv c -> relation c a -> at_site site c ev d ->
  exists b, trace target_step a ev b /\ relation d b.
Definition covers_source :=
  forall c ev d, inv c -> source_step c ev d ->
  exists site, In site sites /\ at_site site c ev d.
Definition source_preserves := forall c ev d, inv c -> source_step c ev d -> inv d.
Definition validate_site site :=
  match evidence_for site with Some w => check_site site w | None => false end.
Definition validate_translation := forallb validate_site sites.
Theorem validate_translation_exact : validate_translation = true <->
  forall site, In site sites -> exists w, evidence_for site = Some w /\ check_site site w = true.
Proof.
  unfold validate_translation. rewrite forallb_forall. split.
  - intros H site J. specialize (H site J). unfold validate_site in H.
    destruct (evidence_for site) as [w|] eqn:W; [exists w; auto|discriminate].
  - intros H site J. destruct (H site J) as [w [W K]]. unfold validate_site. now rewrite W.
Qed.
Theorem missing_site_refuses : forall site, In site sites -> evidence_for site = None ->
  validate_translation = false.
Proof.
  intros site J N. destruct validate_translation eqn:Checked; [|reflexivity].
  rewrite validate_translation_exact in Checked. destruct (Checked site J) as [w [W _]]. congruence.
Qed.

(* This is an explicit proof obligation for the checker, not a premise that
   the translator itself is correct. The checker may be a Rocq proof, a
   reflected decidable local rule, or a separately proved validator. *)
Hypothesis validator_sound : forall site w, check_site site w = true -> site_refines site.
Theorem validated_site_sound : validate_translation = true ->
  forall site, In site sites -> site_refines site.
Proof.
  intros H site J. rewrite validate_translation_exact in H.
  destruct (H site J) as [w [_ K]]. exact (validator_sound site w K).
Qed.
Theorem validated_simulation : covers_source -> source_preserves ->
  validate_translation = true -> simulation source_step target_step (fun c a => inv c /\ relation c a).
Proof.
  intros Cover Stable Valid c a ev d [I R] Step.
  destruct (Cover c ev d I Step) as [site [Listed Loc]].
  destruct (validated_site_sound Valid site Listed c a ev d I R Loc) as [b [T Q]].
  exists b. split; [exact T|split; [eapply Stable; eauto|exact Q]].
Qed.

(* Coverage can also be supplied as a proof of local judgments, with no
   executable validator. This permits inductively proved symbolic rules. *)
Theorem proved_simulation : covers_source -> source_preserves ->
  (forall site, In site sites -> site_refines site) ->
  simulation source_step target_step (fun c a => inv c /\ relation c a).
Proof.
  intros Cover Stable Loc c a ev d [I R] S.
  destruct (Cover c ev d I S) as [site [J K]].
  destruct (Loc site J c a ev d I R K) as [b [T Q]].
  exists b. split; [exact T|split; [eapply Stable; eauto|exact Q]].
Qed.

Context {Input Obs : Type}.
Variable source_init : Input -> C -> Prop.
Variable target_init : Input -> A -> Prop.
Variable source_final : C -> Obs -> Prop.
Variable target_final : A -> Obs -> Prop.
Theorem validated_execution_refinement : covers_source -> source_preserves ->
  validate_translation = true ->
  (forall i c, source_init i c -> inv c /\ exists a, target_init i a /\ relation c a) ->
  (forall c a o, inv c -> relation c a -> source_final c o -> target_final a o) ->
  execution_refinement source_step target_step source_init target_init source_final target_final.
Proof.
  intros Cover Stable Valid Start Finish.
  refine {| state_relation := fun c a => inv c /\ relation c a |}.
  - intros i c J. destruct (Start i c J) as [I [a [Init R]]]. exists a. auto.
  - now apply validated_simulation.
  - intros c a o [I R] F. eapply Finish; eauto.
Qed.
End Validation.

(* Decidable finite inventory checks. This is intentionally separate from
   covers_source: a Clang extraction may omit nodes even if these checks pass.
   Site identities must include instantiated bodies and implicit operations,
   not only source locations. *)
Section Inventory.
Context {Node : Type}.
Variable eqb : Node -> Node -> bool.
Hypothesis eqb_exact : forall a b, eqb a b = true <-> a = b.
Definition contains n ns := existsb (eqb n) ns.
Lemma contains_exact : forall n ns, contains n ns = true <-> In n ns.
Proof.
  intros n ns. unfold contains. rewrite existsb_exists. split.
  - intros [m [H E]]. apply eqb_exact in E. now subst m.
  - intro H. exists n. split; [exact H|apply eqb_exact; reflexivity].
Qed.
Fixpoint uniqueb (ns : list Node) :=
  match ns with [] => true | n::rest => negb (contains n rest) && uniqueb rest end.
Theorem uniqueb_exact : forall ns, uniqueb ns = true <-> NoDup ns.
Proof.
  induction ns as [|n ns IH]; simpl.
  - split; intro H; [constructor|reflexivity].
  - rewrite andb_true_iff, negb_true_iff, IH. split.
    + intros [H D]. constructor; [|exact D]. intro J. apply contains_exact in J. congruence.
    + intro H. inversion H as [|? ? N D]; subst. split; [|exact D].
      destruct (contains n ns) eqn:E; [apply contains_exact in E; contradiction|reflexivity].
Qed.
Definition subsetb (a b : list Node) := forallb (fun n => contains n b) a.
Theorem subsetb_exact : forall a b, subsetb a b = true <-> incl a b.
Proof.
  intros a b. unfold subsetb, incl. rewrite forallb_forall. split;
    intros H n J; [apply contains_exact; auto|apply contains_exact; auto].
Qed.
Definition same_inventory a b := uniqueb a && uniqueb b && subsetb a b && subsetb b a.
Theorem same_inventory_exact : forall a b, same_inventory a b = true <->
  NoDup a /\ NoDup b /\ incl a b /\ incl b a.
Proof.
  intros a b. unfold same_inventory. repeat rewrite andb_true_iff.
  rewrite !uniqueb_exact, !subsetb_exact. tauto.
Qed.
End Inventory.

(* Independent semantic correspondences across source, AST and execution IR.
   Distinct step systems prevent a model defined from the desired answer from
   being confused with source semantics. Independence itself is reviewed at
   the instantiation; it cannot be inferred merely from these types. *)
Theorem source_ast_ir {Src Ast IR E I O}
    (ss : transition Src E) (ast : transition Ast E) (ir : transition IR E)
    (si : I -> Src -> Prop) (ai : I -> Ast -> Prop) (ii : I -> IR -> Prop)
    (sf : Src -> O -> Prop) (af : Ast -> O -> Prop) (irf : IR -> O -> Prop) :
  execution_refinement ss ast si ai sf af -> execution_refinement ast ir ai ii af irf ->
  forall i ev o, executes ss si sf i ev o -> executes ir ii irf i ev o.
Proof.
  intros A B i ev o H. eapply refine_execution; [exact B|]. eapply refine_execution; [exact A|exact H].
Qed.
End TranslationRefinement.
