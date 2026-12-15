(* Semantic composition of the independently reconstructed specification.
   Leaves are already stated in core terms. This proves that connectives and
   quantified requirements do not let an undefined atom prove a proposition;
   it does not yet prove the translation of every VIR/C++ atomic operation. *)
From Stdlib Require Import List Bool.
From CppL Require Import Syntax Semantics.
Import ListNotations.

Record specification_parts := SpecificationParts {
  specification_stated : prop;
  specification_required : option prop;
  specification_truth : prop
}.
Definition join_requirements (a b : option prop) : option prop :=
  match a,b with
  | Some x,Some y => Some (PAnd x y)
  | None,_ => b | _,None => a end.
Definition require_before (r : option prop) (p : prop) : prop :=
  match r with Some q => PAnd q p | None => p end.
Definition atomic_specification (truth : prop) (r : option prop) :=
  SpecificationParts (require_before r truth) r truth.
Inductive specification_junction := SpecAnd | SpecOr | SpecImplies | SpecEquivalent.
Definition selected_requirement j (a : prop) (b : option prop) :=
  option_map (fun q => match j with SpecOr => POr a q | _ => PImp a q end) b.
Definition combine_specification j l r :=
  let lt := specification_truth l in let rt := specification_truth r in
  let lr := specification_required l in let rr := specification_required r in
  let ls := specification_stated l in let rs := specification_stated r in
  match j with
  | SpecAnd => SpecificationParts (PAnd ls rs)
      (join_requirements lr (selected_requirement SpecAnd lt rr)) (PAnd lt rt)
  | SpecOr => SpecificationParts (require_before lr (POr lt rs))
      (join_requirements lr (selected_requirement SpecOr lt rr)) (POr lt rt)
  | SpecImplies => SpecificationParts (require_before lr (PImp lt rs))
      (join_requirements lr (selected_requirement SpecImplies lt rr)) (PImp lt rt)
  | SpecEquivalent =>
      let required := join_requirements lr rr in
      let truth := PAnd (PImp lt rt) (PImp rt lt) in
      SpecificationParts (require_before required truth) required truth
  end.
Definition all_members T member p := PAll T (match member with Some m => PImp m p | None => p end).
Definition some_member T member p := PEx T (match member with Some m => PAnd m p | None => p end).
Definition all_specification T member s :=
  SpecificationParts (all_members T member (specification_stated s))
    (option_map (all_members T member) (specification_required s))
    (all_members T member (specification_truth s)).
Definition some_specification T member s :=
  let stated := some_member T member (specification_stated s) in
  SpecificationParts stated (option_map (some_member T member) (specification_required s)) stated.

Inductive specification_tree :=
| SpecAtom : prop -> option prop -> specification_tree
| SpecJoin : specification_junction -> specification_tree -> specification_tree -> specification_tree
| SpecAll : ty -> option prop -> specification_tree -> specification_tree
| SpecSome : ty -> option prop -> specification_tree -> specification_tree.
Fixpoint compose_specification s :=
  match s with
  | SpecAtom p r => atomic_specification p r
  | SpecJoin j l r => combine_specification j (compose_specification l) (compose_specification r)
  | SpecAll T m q => all_specification T m (compose_specification q)
  | SpecSome T m q => some_specification T m (compose_specification q)
  end.

Section Interpretation.
Variable Abs : Type.
Variable I : interp Abs.
Definition requirement_holds (rho : list (val Abs)) r :=
  match r with Some p => holds Abs I rho p | None => True end.
Definition coherent_specification s := forall rho,
  holds Abs I rho (specification_stated s) <->
    requirement_holds rho (specification_required s) /\ holds Abs I rho (specification_truth s).
Lemma joined_requirements_exact : forall rho l r,
  requirement_holds rho (join_requirements l r) <-> requirement_holds rho l /\ requirement_holds rho r.
Proof. intros rho [l|] [r|]; cbn [join_requirements requirement_holds holds]; tauto. Qed.
Lemma require_before_exact : forall rho r p,
  holds Abs I rho (require_before r p) <-> requirement_holds rho r /\ holds Abs I rho p.
Proof. intros rho [r|] p; cbn [require_before requirement_holds holds]; tauto. Qed.
Lemma atomic_specification_coherent : forall p r, coherent_specification (atomic_specification p r).
Proof. intros p r rho; apply require_before_exact. Qed.
Theorem combine_specification_coherent : forall j l r,
  coherent_specification l -> coherent_specification r -> coherent_specification (combine_specification j l r).
Proof.
  intros j [ls lr lt] [rs rr rt] L R rho.
  specialize (L rho); specialize (R rho).
  destruct j; destruct lr as [lq|]; destruct rr as [rq|];
    cbn [combine_specification specification_stated specification_required specification_truth
      join_requirements selected_requirement option_map require_before requirement_holds holds] in *;
    tauto.
Qed.
Theorem all_specification_coherent : forall T member s,
  coherent_specification s -> coherent_specification (all_specification T member s).
Proof.
  intros T [m|] [stated [required|] truth] H rho;
    unfold coherent_specification in H;
    cbn [all_specification all_members specification_stated specification_required specification_truth
      option_map requirement_holds holds] in *.
  - split.
    + intro A. split; intros v D M.
      * exact (proj1 (proj1 (H (v::rho)) (A v D M))).
      * exact (proj2 (proj1 (H (v::rho)) (A v D M))).
    + intros [A B] v D M. apply (proj2 (H (v::rho))). split; auto.
  - split.
    + intro A. split; [constructor|]. intros v D M. exact (proj2 (proj1 (H (v::rho)) (A v D M))).
    + intros [_ A] v D M. apply (proj2 (H (v::rho))). split; auto.
  - split.
    + intro A. split; intros v D.
      * exact (proj1 (proj1 (H (v::rho)) (A v D))).
      * exact (proj2 (proj1 (H (v::rho)) (A v D))).
    + intros [A B] v D. apply (proj2 (H (v::rho))). split; auto.
  - split.
    + intro A. split; [constructor|]. intros v D. exact (proj2 (proj1 (H (v::rho)) (A v D))).
    + intros [_ A] v D. apply (proj2 (H (v::rho))). split; auto.
Qed.
Theorem some_specification_coherent : forall T member s,
  coherent_specification s -> coherent_specification (some_specification T member s).
Proof.
  intros T [m|] [stated [required|] truth] H rho;
    unfold coherent_specification in H;
    cbn [some_specification some_member specification_stated specification_required specification_truth
      option_map requirement_holds holds] in *.
  - split.
    + intros A. split; [|exact A]. destruct A as [v [D [M S]]]. exists v. split; [exact D|].
      split; [exact M|exact (proj1 (proj1 (H (v::rho)) S))].
    + intros [_ A]. exact A.
  - tauto.
  - split.
    + intros A. split; [|exact A]. destruct A as [v [D S]]. exists v. split; [exact D|].
      exact (proj1 (proj1 (H (v::rho)) S)).
    + intros [_ A]. exact A.
  - tauto.
Qed.
Theorem composed_specification_coherent : forall tree,
  coherent_specification (compose_specification tree).
Proof.
  induction tree as [p r|j l IHl r IHr|T m q IH|T m q IH]; cbn [compose_specification];
    auto using atomic_specification_coherent, combine_specification_coherent,
      all_specification_coherent, some_specification_coherent.
Qed.
Theorem composed_truth_requires_definedness : forall tree rho,
  holds Abs I rho (specification_stated (compose_specification tree)) ->
  requirement_holds rho (specification_required (compose_specification tree)).
Proof. intros tree rho E. exact (proj1 (proj1 (composed_specification_coherent tree rho) E)). Qed.
Theorem composed_defined_truth_suffices : forall tree rho,
  requirement_holds rho (specification_required (compose_specification tree)) ->
  holds Abs I rho (specification_truth (compose_specification tree)) ->
  holds Abs I rho (specification_stated (compose_specification tree)).
Proof. intros tree rho D T. apply (proj2 (composed_specification_coherent tree rho)); auto. Qed.

(* Direct semantic corollaries, not just syntactic equality of two lowerers. *)
Theorem disjunction_skips_right_requirement : forall rho l r,
  coherent_specification l -> coherent_specification r ->
  holds Abs I rho (specification_stated l) ->
  holds Abs I rho (specification_stated (combine_specification SpecOr l r)).
Proof.
  intros rho [ls lr lt] [rs rr rt] L R E. specialize (L rho).
  destruct lr; cbn [combine_specification require_before specification_stated specification_truth
    specification_required requirement_holds holds] in *; tauto.
Qed.
Theorem implication_cannot_hide_undefined_premise : forall rho l r,
  holds Abs I rho (specification_stated (combine_specification SpecImplies l r)) ->
  requirement_holds rho (specification_required l).
Proof.
  intros rho [ls lr lt] r E. destruct lr;
    cbn [combine_specification require_before specification_stated specification_required requirement_holds holds] in *;
    tauto.
Qed.
Theorem equivalence_requires_both_operands : forall rho l r,
  holds Abs I rho (specification_stated (combine_specification SpecEquivalent l r)) ->
  requirement_holds rho (specification_required l) /\ requirement_holds rho (specification_required r).
Proof.
  intros rho [ls lr lt] [rs rr rt] E. destruct lr; destruct rr;
    cbn [combine_specification join_requirements require_before specification_stated specification_required
      requirement_holds holds] in *; tauto.
Qed.

(* REFINE-003: an Eq at a restricted verification type has the equality
   of the erased carrier as its truth, and both memberships as requirements.
   These are the core propositions generated by the definedness traversal. *)
Definition membership_equality T a b left right :=
  atomic_specification (PEq T a b) (Some (PAnd left right)).

Theorem membership_equality_exact : forall rho T a b left right,
  holds Abs I rho (specification_stated (membership_equality T a b left right)) <->
    holds Abs I rho left /\ holds Abs I rho right /\
    holds Abs I rho (PEq T a b).
Proof.
  intros. cbn [membership_equality atomic_specification specification_stated
    require_before holds]. tauto.
Qed.

Theorem membership_equality_cannot_be_hidden_by_disjunction : forall rho T a b left right r,
  holds Abs I rho (specification_stated
    (combine_specification SpecOr (membership_equality T a b left right) r)) ->
  holds Abs I rho left /\ holds Abs I rho right.
Proof.
  intros rho T a b left right r H.
  cbn [membership_equality atomic_specification combine_specification
    specification_stated specification_required specification_truth require_before holds] in H.
  tauto.
Qed.

(* CXXTYPE-006: the same proposition shape used for every present set/map
   key and every in-range sequence or present mapped value. The key must
   have the core carrier type, but need not already inhabit the refinement;
   that is a conclusion when the membership channel says it is present. *)
Theorem guarded_collection_membership_application : forall rho T guard member key,
  dom Abs I T (eval Abs I rho key) ->
  holds Abs I rho (PAll T (PImp guard member)) ->
  holds Abs I rho (pinst key 0 guard) ->
  holds Abs I rho (pinst key 0 member).
Proof.
  intros rho T guard member key D H G.
  apply (proj2 (holds_pinst0 Abs I member key rho)).
  cbn [holds] in H.
  apply (H (eval Abs I rho key) D).
  exact (proj1 (holds_pinst0 Abs I guard key rho) G).
Qed.

Theorem present_key_and_value_membership : forall rho T present key_member value_member key,
  dom Abs I T (eval Abs I rho key) ->
  holds Abs I rho (PAll T (PImp present (PAnd key_member value_member))) ->
  holds Abs I rho (pinst key 0 present) ->
  holds Abs I rho (pinst key 0 key_member) /\ holds Abs I rho (pinst key 0 value_member).
Proof.
  intros rho T present key_member value_member key D H P.
  pose proof (guarded_collection_membership_application rho T present
    (PAnd key_member value_member) key D H P) as Members.
  cbn [pinst holds] in Members. exact Members.
Qed.
End Interpretation.
