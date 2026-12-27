(* RFC 0050. Arbitrary substitution for atoms in the actual kernel
   derivation. No assumption about decidability or the carrier of a token. *)
From Stdlib Require Import List Bool PeanoNat Peano_dec Lia Permutation.
From CppL Require Import Syntax Semantics Typing Checker Normalize Certificate
  Linear NativeArithmeticCertificate BoundedKernel.
Import ListNotations.

Fixpoint structural (e : evid certificate) : bool :=
  match e with
  | @EHyp _ _ => true
  | @EImpI _ _ a | @EAndE _ _ a _ | @EOrI _ a _ | @EFalseE _ a => structural a
  | @EImpE _ _ a b | @EAndI _ a b => structural a && structural b
  | @EOrE _ _ d l r => structural d && structural l && structural r
  | _ => false
  end.

Section Substitution.
Variable atom : prop -> Prop.

Fixpoint interpret (p : prop) : Prop :=
  match p with
  | PImp a b => interpret a -> interpret b
  | PAnd a b => interpret a /\ interpret b
  | POr a b => interpret a \/ interpret b
  | PFalse => False
  | _ => atom p
  end.

Definition premises (G : list ty) (H : list (prop * nat)) :=
  forall k p n, nth_error H k = Some (p,n) -> n = length G /\ interpret p.

Lemma extend : forall G H p, premises G H -> interpret p ->
  premises G ((p,length G)::H).
Proof.
  intros G H p E V [|k] q n R.
  - cbn in R. inversion R. subst. auto.
  - exact (E k q n R).
Qed.

Variable C : context.
Section Parameters.
Variable normalizer : term -> term.
Variable linear : list ty -> list prop -> prop -> certificate -> bool.
Local Abbreviation run := (chk (c_sig C) normalizer certificate linear).

Theorem structural_substitution : forall e G H p,
  structural e = true -> run G H p e = true -> premises G H -> interpret p.
Proof.
  fix IH 1.
  intros e G H p S E D.
  destruct e as [| | |k|a u|r u v| | | |u v|r u side|u side|r d u v|u| | | | |];
    cbn [structural] in S; try discriminate; cbn [chk] in E.
  - destruct (nth_error H k) as [[q n]|] eqn:N; try discriminate.
    destruct (D k q n N) as [-> HQ].
    rewrite Nat.sub_diag, pshift_zero in E.
    apply prop_eqb_eq in E. now subst.
  - destruct p as [| | |b q| | |]; try discriminate.
    apply andb_true_iff in E as [_ EU].
    cbn [interpret]. intro B. exact (IH u G _ q S EU (extend G H b D B)).
  - apply andb_true_iff in S as [SU SV].
    apply andb_true_iff in E as [_ E].
    destruct r as [| | |a b| | |]; try discriminate.
    repeat rewrite andb_true_iff in E. destruct E as [[EU EV] R].
    apply prop_eqb_eq in R. subst p.
    exact ((IH u G H _ SU EU D) (IH v G H a SV EV D)).
  - destruct p as [| | | |a b| |]; try discriminate.
    apply andb_true_iff in S as [SU SV].
    apply andb_true_iff in E as [EU EV].
    exact (conj (IH u G H a SU EU D) (IH v G H b SV EV D)).
  - apply andb_true_iff in E as [_ E].
    destruct r as [| | | |a b| |]; try discriminate.
    apply andb_true_iff in E as [EU R]. apply prop_eqb_eq in R. subst p.
    destruct (IH u G H _ S EU D) as [A B]. destruct side; assumption.
  - destruct p as [| | | | |a b|]; try discriminate.
    cbn [interpret]. destruct side.
    + right. exact (IH u G H _ S E D).
    + left. exact (IH u G H _ S E D).
  - apply andb_true_iff in E as [_ E].
    destruct r as [| | | | |a b|]; try discriminate.
    repeat rewrite andb_true_iff in S, E.
    destruct S as [[SD SU] SV]. destruct E as [[ED EU] EV].
    destruct (IH d G H _ SD ED D) as [A | B].
    + exact ((IH u G H _ SU EU D) A).
    + exact ((IH v G H _ SV EV D) B).
  - exact (False_rect _ (IH u G H PFalse S E D)).
Qed.

Fixpoint uniform (p : prop) (e : evid certificate) {struct p} : bool :=
  match p with
  | PAll _ q => match e with @EAllI _ _ u => uniform q u | _ => false end
  | _ => structural e
  end.

Fixpoint body (p : prop) : Prop :=
  match p with PAll _ q => body q | _ => interpret p end.

Lemma open_tokens : forall p e G, uniform p e = true ->
  run G [] p e = true -> body p.
Proof.
  assert (Empty : forall G, premises G []).
  { intros G [|k] q n E; discriminate. }
  induction p; intros e G U E; cbn [uniform] in U; cbn [body];
    try exact (structural_substitution e G [] _ U E (Empty G)).
  destruct e; try discriminate.
  apply andb_true_iff in E as [_ E]. eapply IHp; eauto.
Qed.

Theorem typed_checked : forall p e,
  uniform p e = true ->
  check (c_sig C) normalizer certificate linear p e = true -> body p.
Proof.
  intros p e U E. unfold check in E.
  apply andb_true_iff in E as [_ E]. exact (open_tokens p e [] U E).
Qed.
End Parameters.

Theorem typed_replay_sound : forall (M : model C) p e,
  uniform p e = true -> bounded_kernel_check C p e = true ->
  holds (m_carrier C M) (m_interp C M) [] p /\ body p.
Proof.
  intros M p e U E. split.
  - exact (bounded_kernel_sound C M p e E).
  - unfold bounded_kernel_check in E. eapply typed_checked; eauto.
Qed.
End Substitution.

(* Split only through positive prefixes. In particular neither an
   existential nor the premise of an implication is a prefix here. *)
Inductive branch_split : Prop -> Prop -> Prop -> Prop :=
| BS_and (P Q : Prop) : branch_split (P /\ Q) P Q
| BS_iff (P Q : Prop) : branch_split (P <-> Q) (P -> Q) (Q -> P)
| BS_cases (P Q R : Prop) : branch_split (P \/ Q -> R) (P -> R) (Q -> R)
| BS_imp (H P L R : Prop) : branch_split P L R ->
    branch_split (H -> P) (H -> L) (H -> R)
| BS_all (A : Type) (P L R : A -> Prop) : (forall x, branch_split (P x) (L x) (R x)) ->
    branch_split (forall x, P x) (forall x, L x) (forall x, R x).

Theorem branch_split_sound : forall P L R, branch_split P L R -> (P <-> L /\ R).
Proof.
  intros P L R H. induction H; try tauto.
  split.
  - intros p. split; intro x; apply (H0 x), p.
  - intros [l r] x. apply (H0 x). split; auto.
Qed.

(* A leaf recovery uses the interpretation of its own telescope.
   The proof checked at the common prefix is uniform, so both recovery
   functions can choose their interpretations independently. *)
Inductive branch_tree : Prop -> prop -> Prop :=
| BT_leaf P p : ((forall atom, interpret atom p) -> P) -> branch_tree P p
| BT_split P L R l r : branch_split P L R ->
    branch_tree L l -> branch_tree R r -> branch_tree P (PAnd l r).

Fixpoint branch_body (p : prop) : prop :=
  match p with PAll _ q => branch_body q | _ => p end.

Theorem branch_tree_sound : forall P p, branch_tree P p ->
    (forall atom, interpret atom p) -> P.
Proof.
  intros P p B. induction B as [P p recover|P L R l r S _ IL _ IR].
  - exact recover.
  - intros H. apply (proj2 (branch_split_sound _ _ _ S)). split.
    + apply IL. intro atom. exact (proj1 (H atom)).
    + apply IR. intro atom. exact (proj2 (H atom)).
Qed.

Theorem branch_body_exact : forall atom p, body atom p -> interpret atom (branch_body p).
Proof. intros atom p. induction p; simpl; auto. Qed.

(* Positive equality reduction is sufficient in only one direction. *)
Theorem binary_congruence : forall (A B R : Type) (f : A -> B -> R) x y u v,
    x = y /\ u = v -> f x u = f y v.
Proof. intros A B R f x y u v [-> ->]. reflexivity. Qed.

Theorem instantiate_checked : forall (G D : Type) (H P : G -> Prop) (s : D -> G),
    (forall g, H g -> P g) -> forall d, H (s d) -> P (s d).
Proof. intros G D H P s proof d h. exact (proof (s d) h). Qed.

Example refused_refl : structural (@ERefl certificate) = false.
Proof. reflexivity. Qed.

Theorem structural_cases : forall q d l r,
    structural (@EOrE certificate q d l r) = true <->
    structural d = true /\ structural l = true /\ structural r = true.
Proof. intros. simpl. rewrite !andb_true_iff. tauto. Qed.

(* SCHEMA-068. Take an arbitrary source valuation. Each entry is the
   denotation of a checked scalar occurrence, including the complete
   selected branch for a conditional. No domain enumeration is needed. *)
Section ScalarObservations.
  Context {G A : Type}.
  Definition observations (terms : list (G -> A)) (g : G) :=
    map (fun f => f g) terms.

  Theorem observation_slot : forall terms i (f : G -> A) g,
      nth_error terms i = Some f ->
      nth_error (observations terms g) i = Some (f g).
  Proof.
    intros terms i f g H. unfold observations.
    rewrite nth_error_map, H. reflexivity.
  Qed.

  Theorem observation_substitution : forall (D : Type) (s : D -> G) terms d,
      observations terms (s d) =
      map (fun f : G -> A => (fun x => f (s x)) d) terms.
  Proof. reflexivity. Qed.

  Definition pointwise (g : G) (xs ys : list (G -> A)) :=
    Forall2 (fun x y => x g = y g) xs ys.

  Theorem observation_tuple : forall g xs ys,
      pointwise g xs ys <-> observations xs g = observations ys g.
  Proof.
    intros g xs ys. unfold pointwise, observations. split.
    - intro E. induction E; simpl; congruence.
    - revert ys. induction xs as [|x xs IH]; intros [|y ys] H;
        simpl in H; try discriminate.
      + constructor.
      + injection H as E R. constructor; auto.
  Qed.

  Definition observation_guard (op : G -> list A -> A) g xs ys :=
    pointwise g xs ys ->
    op g (observations xs g) = op g (observations ys g).

  Theorem observation_coverage : forall (terms : list (G -> A)) g,
      exists values,
        (forall i f, nth_error terms i = Some f -> nth_error values i = Some (f g)) /\
        (forall op xs ys, observation_guard op g xs ys).
  Proof.
    intros terms g. exists (observations terms g). split.
    - intros. now apply observation_slot.
    - intros op xs ys H. rewrite (proj1 (observation_tuple g xs ys) H).
      reflexivity.
  Qed.

  Theorem observation_replay : forall (terms : list (G -> A)) (claim : G -> Prop)
      (target : list A -> Prop),
      (forall values, target values) ->
      (forall g, target (observations terms g) -> claim g) ->
      forall g, claim g.
  Proof. intros terms claim target verified reflect g. apply reflect, verified. Qed.
End ScalarObservations.

(* A path lists actual premises. Each edge can be used in either
   direction. For a collection the relation is its extensional one. *)
Section EqualityPaths.
  Context {A : Type} (R : A -> A -> Prop).
  Fixpoint path_facts (x : A) (middle : list A) (y : A) : Prop :=
    match middle with
    | [] => R x y \/ R y x
    | z :: rest => (R x z \/ R z x) /\ path_facts z rest y
    end.
  Theorem path_sound :
      (forall x y, R x y -> R y x) ->
      (forall x y z, R x y -> R y z -> R x z) ->
      forall middle x y, path_facts x middle y -> R x y.
  Proof.
    intros S T middle. induction middle as [|z rest IH]; simpl.
    - intros x y [H|H]; auto.
    - intros x y [E H]. apply (T x z y); [destruct E; auto | now apply IH].
  Qed.
End EqualityPaths.

(* Split a tuple at its declared scalar positions. A and B may each
   be products. The opaque coordinates have no numeric representation. *)
Theorem mixed_observation_guard : forall (A B C : Type) (f : A -> B -> C)
    (x y : A) (a b : B) middle,
    path_facts eq x middle y ->
    a = b -> f x a = f y b.
Proof.
  intros A B C f x y a b middle path same.
  pose proof (path_sound (@eq A) (@eq_sym A) (@eq_trans A) middle x y path) as E.
  now rewrite E, same.
Qed.

Theorem opaque_conjunct : forall (H P : Prop),
    (H -> P) -> H -> (P <-> True).
Proof. intros H P derive h. split; [intros; exact I | intros; exact (derive h)]. Qed.

(* Instantiate the universally checked scalar implication only after
   introducing the actual source domains and hypotheses. Each additional
   guard and each replacement of an opaque atom is justified under H. *)
Theorem mixed_observation_replay : forall (G A : Type)
    (terms : list (G -> A)) (H Q : G -> Prop) (guards goal : list A -> Prop),
    (forall xs, guards xs -> goal xs) ->
    (forall g, H g -> guards (observations terms g)) ->
    (forall g, H g -> (goal (observations terms g) <-> Q g)) ->
    forall g, H g -> Q g.
Proof.
  intros G A terms H Q guards goal proof covers reflects g h.
  exact (proj1 (reflects g h) (proof _ (covers g h))).
Qed.

Section CollectionObservations.
  Context {K V : Type}.
  Definition maps_equivalent (m n : K -> option V) :=
    forall k, m k = n k.
  (* CXXTYPE-016. The two reads are the total branch expressions.
     Their fallback arms are unconstrained at absent keys. *)
  Theorem collection_set : forall (s t : K -> Prop),
      (forall k, s k -> t k) -> (forall k, t k -> s k) ->
      forall k, s k <-> t k.
  Proof. intros s t F B k. split; auto. Qed.

  Theorem collection_map : forall (m n : K -> option V) (x y : K -> V),
      (forall k, m k <> None <-> n k <> None) ->
      (forall k v, m k = Some v -> x k = v) ->
      (forall k v, n k = Some v -> y k = v) ->
      (forall k, x k = y k) -> maps_equivalent m n.
  Proof.
    intros m n x y D X Y E k. specialize (D k).
    destruct (m k) as [v|] eqn:M, (n k) as [w|] eqn:N.
    - now rewrite <- (X k v M), <- (Y k w N), E.
    - exfalso. apply (proj1 D); [discriminate | reflexivity].
    - exfalso. apply (proj2 D); [discriminate | reflexivity].
    - reflexivity.
  Qed.

  Theorem collection_sequence : forall (s t : list V) (x y : nat -> V),
      length s = length t ->
      (forall i v, nth_error s i = Some v -> x i = v) ->
      (forall i v, nth_error t i = Some v -> y i = v) ->
      (forall i, x i = y i) -> s = t.
  Proof.
    induction s as [|a s IH]; intros [|b t] x y L X Y E; simpl in L; try discriminate.
    - reflexivity.
    - f_equal.
      + now rewrite <- (X 0 a eq_refl), <- (Y 0 b eq_refl), E.
      + apply (IH t (fun i => x (S i)) (fun i => y (S i))).
        * now injection L.
        * exact (fun i => X (S i)).
        * exact (fun i => Y (S i)).
        * exact (fun i => E (S i)).
  Qed.

  (* CXXTYPE-016. The same principle with each read under its own bound, as
     `CollectionTerms.list_read_ext` states it for dependent reads. No total
     expression stands for a read outside its bound, so no term of the
     element type is named and that type may have no value. *)
  Theorem collection_sequence_guarded : forall (s t : list V),
      length s = length t ->
      (forall i, i < length s /\ i < length t ->
          forall v w, nth_error s i = Some v -> nth_error t i = Some w -> v = w) ->
      s = t.
  Proof.
    induction s as [|a s IH]; intros [|b t] L E; simpl in L; try discriminate; [reflexivity|].
    injection L as L. f_equal.
    - apply (E 0); [simpl; lia | reflexivity | reflexivity].
    - apply (IH t L). intros i [Hs Ht]. apply (E (S i)). simpl. lia.
  Qed.

  Theorem membership_transfer : forall (s t : K -> Prop) i j,
      (forall k, s k <-> t k) -> i = j -> s i -> t j.
  Proof. intros s t i j E ->. apply (proj1 (E j)). Qed.
  Theorem read_transfer : forall (m n : K -> option V) i j x y,
      maps_equivalent m n -> i = j -> m i = Some x -> n j = Some y -> x = y.
  Proof.
    intros m n i j x y E -> X Y. rewrite (E j), Y in X. now inversion X.
  Qed.
  Theorem size_transfer : forall (xs ys : list V),
      (forall i, nth_error xs i = nth_error ys i) -> length xs = length ys.
  Proof.
    induction xs as [|x xs IH]; intros [|y ys] H; simpl; auto.
    - specialize (H 0). discriminate.
    - specialize (H 0). discriminate.
    - f_equal. apply IH. intro i. exact (H (S i)).
  Qed.
End CollectionObservations.

Theorem predicate_transport : forall (A B : Type) (P : A -> B -> Prop) x x' y y',
    P x y -> x = x' -> y = y' -> P x' y'.
Proof. intros A B P x x' y y' H -> ->. exact H. Qed.

(* A common-context application has a value before extending the
   telescope. A bound argument that only exists under the quantifier
   cannot provide this function. The codomain can depend on g. *)
Theorem applied_witness : forall (G : Type) (T : G -> Type)
    (f : forall g, T g) (P : forall g, T g -> Prop),
    (forall g, P g (f g)) -> forall g, exists x, P g x.
Proof. intros G T f P H g. exists (f g). apply H. Qed.

Theorem applied_universal : forall (G : Type) (T : G -> Type)
    (f : forall g, T g) (P : forall g, T g -> Prop),
    (forall g x, P g x) -> forall g, P g (f g).
Proof. intros G T f P H g. apply H. Qed.

(* SCHEMA-009,026. Each new branch is an ordinary instance at a
   well-typed actual. The predicate of a later branch can depend on
   the earlier choice. The uninstantiated formula remains available. *)
Inductive component_projection : Prop -> Prop -> Prop :=
| CP_same (P : Prop) : component_projection P P
| CP_some (A : Type) (P : A -> Prop) (a : A) Q :
    component_projection (P a) Q ->
    component_projection (exists x, P x) ((exists x, P x) \/ Q)
| CP_all (A : Type) (P : A -> Prop) (a : A) Q :
    component_projection (P a) Q ->
    component_projection (forall x, P x) ((forall x, P x) /\ Q)
| CP_and P Q R S : component_projection P Q -> component_projection R S ->
    component_projection (P /\ R) (Q /\ S)
| CP_or P Q R S : component_projection P Q -> component_projection R S ->
    component_projection (P \/ R) (Q \/ S)
| CP_imp P Q R S : component_projection P Q -> component_projection R S ->
    component_projection (P -> R) (Q -> S)
| CP_trans P Q R : component_projection P Q -> component_projection Q R ->
    component_projection P R.

Theorem component_projection_sound : forall P Q, component_projection P Q -> (P <-> Q).
Proof.
  intros P Q H. induction H; try tauto.
  - split; [now left|]. intros [E|B]; [exact E|]. exists a. now apply IHcomponent_projection.
  - split; [|tauto]. intros E. split; [exact E|]. apply IHcomponent_projection, E.
Qed.

(* SCHEMA-026,067. Only conjunction projections and actual inhabitants
   of the next domain can select a fact. An implication in the final
   body remains an implication. A later domain may depend on the actual. *)
Inductive selected (H : Prop) : Prop -> Prop :=
| Sel_here : selected H H
| Sel_left P Q : selected H (P /\ Q) -> selected H P
| Sel_right P Q : selected H (P /\ Q) -> selected H Q
| Sel_all (A : Type) (P : A -> Prop) (x : A) :
    selected H (forall a, P a) -> selected H (P x).

Theorem selected_sound : forall H P, selected H P -> H -> P.
Proof.
  intros H P S h. induction S as [|P Q _ IH|P Q _ IH|A P x _ IH].
  - exact h.
  - exact (proj1 IH).
  - exact (proj2 IH).
  - exact (IH x).
Qed.

(* The original antecedent stays in scope at every step. *)
Inductive selected_context (H : Prop) : Prop -> Prop -> Prop :=
| SC_end Q : selected_context H Q Q
| SC_step F Q R : selected H F -> selected_context H Q R ->
    selected_context H Q (F -> R).

Theorem selected_context_sound : forall H Q R,
    selected_context H Q R -> H -> R -> Q.
Proof.
  intros H Q R S h. induction S as [Q|F Q R D _ IH].
  - exact (fun q => q).
  - intro r. exact (IH (r (selected_sound _ _ D h))).
Qed.

(* The same middle value is required at both ends of a join. There is
   no reverse rule extracting argument equality from a result. *)
Inductive sufficient_goal : Prop -> Prop -> Prop :=
| SG_same P : sufficient_goal P P
| SG_join (A : Type) (x y z : A) L R :
    sufficient_goal (x = y) L -> sufficient_goal (y = z) R ->
    sufficient_goal (x = z) (L /\ R)
| SG_call (A B : Type) (f : A -> B) (x y : A) L :
    sufficient_goal (x = y) L -> sufficient_goal (f x = f y) L.

Theorem sufficient_goal_sound : forall P Q, sufficient_goal P Q -> Q -> P.
Proof.
  intros P Q S. induction S as [P|A x y z L R _ IL _ IR|A B f x y L _ IH].
  - exact (fun p => p).
  - intros [l r]. exact (eq_trans (IL l) (IR r)).
  - intro l. exact (f_equal f (IH l)).
Qed.

Theorem selection_replay : forall H P Q R,
    sufficient_goal P Q -> selected_context H Q R -> (H -> R) -> H -> P.
Proof.
  intros H P Q R L S V h.
  exact (sufficient_goal_sound _ _ L (selected_context_sound _ _ _ S h (V h))).
Qed.

Theorem selection_substitution : forall (G D : Type) (s : D -> G)
    (H P Q R : G -> Prop),
    (forall g, sufficient_goal (P g) (Q g)) ->
    (forall g, selected_context (H g) (Q g) (R g)) ->
    (forall g, H g -> R g) -> forall d, H (s d) -> P (s d).
Proof.
  intros G D s H P Q R L S V d.
  exact (selection_replay _ _ _ _ (L (s d)) (S (s d)) (V (s d))).
Qed.

(* Every leaf can choose a different, possibly empty, telescope G. Its
   local proof must work for all valuations before the split is closed. *)
Theorem selection_leaf : forall (G : Type) (H P Q R : G -> Prop) p,
    (forall g, sufficient_goal (P g) (Q g)) ->
    (forall g, selected_context (H g) (Q g) (R g)) ->
    ((forall atom, interpret atom p) -> forall g, H g -> R g) ->
    branch_tree (forall g, H g -> P g) p.
Proof.
  intros G H P Q R p L S V. apply BT_leaf. intros A g.
  exact (selection_replay _ _ _ _ (L g) (S g) (V A g)).
Qed.

(* SCHEMA-004,009. V enumerates the available slots. Curried semantic
   application accounts for each argument of a saturated source call. *)
Inductive supplied (G V : Type) (T : V -> G -> Type) (env : forall v g, T v g) :
    forall A : G -> Type, (forall g, A g) -> Prop :=
| Supply_ref v : supplied G V T env (T v) (env v)
| Supply_zero : supplied G V T env (fun _ => nat) (fun _ => 0%nat)
| Supply_fst (A : G -> Type) (B : forall g, A g -> Type)
    (p : forall g, {a : A g & B g a}) :
    supplied G V T env (fun g => {a : A g & B g a}) p ->
    supplied G V T env A (fun g => projT1 (p g))
| Supply_snd (A : G -> Type) (B : forall g, A g -> Type)
    (p : forall g, {a : A g & B g a}) :
    supplied G V T env (fun g => {a : A g & B g a}) p ->
    supplied G V T env (fun g => B g (projT1 (p g))) (fun g => projT2 (p g))
| Supply_value (A : G -> Type) (P : forall g, A g -> Prop)
    (r : forall g, {a : A g | P g a}) :
    supplied G V T env (fun g => {a : A g | P g a}) r ->
    supplied G V T env A (fun g => proj1_sig (r g))
| Supply_size (A : G -> Type) (xs : forall g, list (A g)) :
    supplied G V T env (fun g => list (A g)) xs ->
    supplied G V T env (fun _ => nat) (fun g => List.length (xs g))
| Supply_field (I : Type) (B : G -> I -> Type)
    (d : forall g i, B g i) (i : I) :
    supplied G V T env (fun g => forall j, B g j) d ->
    supplied G V T env (fun g => B g i) (fun g => d g i)
| Supply_apply (A : G -> Type) (B : forall g, A g -> Type)
    (f : forall g a, B g a) (x : forall g, A g) :
    supplied G V T env (fun g => forall a, B g a) f ->
    supplied G V T env A x ->
    supplied G V T env (fun g => B g (x g)) (fun g => f g (x g)).

Theorem supplied_substitution : forall G V T env A x,
    supplied G V T env A x -> forall (D : Type) (s : D -> G),
    supplied D V (fun v d => T v (s d)) (fun v d => env v (s d))
      (fun d => A (s d)) (fun d => x (s d)).
Proof.
  intros G V T env A x H. induction H as [v| |A B p _ IH|A B p _ IH|
    A P r _ IH|A xs _ IH|I B d i _ IH|A B f x F IF X IX]; intros D s.
  - exact (Supply_ref D V (fun w d => T w (s d)) (fun w d => env w (s d)) v).
  - apply Supply_zero.
  - exact (Supply_fst D V _ _ (fun d => A (s d)) (fun d => B (s d))
      (fun d => p (s d)) (IH D s)).
  - exact (Supply_snd D V _ _ (fun d => A (s d)) (fun d => B (s d))
      (fun d => p (s d)) (IH D s)).
  - exact (Supply_value D V _ _ (fun d => A (s d)) (fun d => P (s d))
      (fun d => r (s d)) (IH D s)).
  - exact (Supply_size D V _ _ (fun d => A (s d)) (fun d => xs (s d)) (IH D s)).
  - exact (Supply_field D V _ _ I (fun x => B (s x))
      (fun x => d (s x)) i (IH D s)).
  - exact (Supply_apply D V _ _ (fun d => A (s d)) (fun d => B (s d))
      (fun d => f (s d)) (fun d => x (s d)) (IF D s) (IX D s)).
Qed.

Theorem supplied_pair_call : forall G V T env (A : G -> Type)
    (B R : forall g, A g -> Type) (p : forall g, {a : A g & B g a})
    (f : forall g a, B g a -> R g a),
    supplied G V T env (fun g => {a : A g & B g a}) p ->
    supplied G V T env (fun g => forall a, B g a -> R g a) f ->
    supplied G V T env (fun g => R g (projT1 (p g)))
      (fun g => f g (projT1 (p g)) (projT2 (p g))).
Proof.
  intros G V T env A B R p f P F.
  pose proof (Supply_apply G V T env A (fun g a => B g a -> R g a)
    f _ F (Supply_fst G V T env A B p P)) as H.
  exact (Supply_apply G V T env (fun g => B g (projT1 (p g)))
    (fun g _ => R g (projT1 (p g))) _ _ H (Supply_snd G V T env A B p P)).
Qed.

(* SCHEMA-022,026. Check the first application at a, then the
   returned function at b. Both actuals may depend on the valuation. *)
Theorem supplied_reapplication : forall G V T env (A : G -> Type)
    (B : forall g, A g -> Type) (C : forall g a, B g a -> Type)
    (f : forall g a b, C g a b) (a : forall g, A g) (b : forall g, B g (a g)),
    supplied G V T env (fun g => forall x y, C g x y) f ->
    supplied G V T env A a ->
    supplied G V T env (fun g => B g (a g)) b ->
    supplied G V T env (fun g => C g (a g) (b g)) (fun g => f g (a g) (b g)).
Proof.
  intros G V T env A B C f a b F X Y.
  pose proof (Supply_apply G V T env A (fun g x => forall y, C g x y) f a F X) as H.
  exact (Supply_apply G V T env (fun g => B g (a g)) (fun g => C g (a g)) _ b H Y).
Qed.

Theorem supplied_reapplication_substitution : forall G V T env (A B C : G -> Type)
    (f : forall g, A g -> B g -> C g) a b (D : Type) (s : D -> G),
    supplied G V T env (fun g => A g -> B g -> C g) f ->
    supplied G V T env A a -> supplied G V T env B b ->
    supplied D V (fun i d => T i (s d)) (fun i d => env i (s d))
      (fun d => C (s d)) (fun d => f (s d) (a (s d)) (b (s d))).
Proof.
  intros G V T env A B C f a b D s F X Y.
  exact (supplied_substitution G V T env C _
    (supplied_reapplication G V T env A (fun g _ => B g) (fun g _ _ => C g)
      f a b F X Y) D s).
Qed.

Theorem supplied_restricted : forall G V T env (A : G -> Type)
    (P : forall g, A g -> Prop) (r : forall g, {a : A g | P g a}),
    supplied G V T env (fun g => {a : A g | P g a}) r ->
    supplied G V T env A (fun g => proj1_sig (r g)) /\
    forall g, P g (proj1_sig (r g)).
Proof.
  intros G V T env A P r H. split.
  - exact (Supply_value G V T env A P r H).
  - intro g. exact (proj2_sig (r g)).
Qed.

(* SCHEMA-023,026. Select the same ordinal of the same dictionary
   under substitution. The field type may vary with the valuation. *)
Theorem supplied_field_call : forall G V T env (A B : G -> Type)
    (I : Type) (d : forall g, I -> A g -> B g) i (a : forall g, A g),
    supplied G V T env (fun g => I -> A g -> B g) d ->
    supplied G V T env A a ->
    supplied G V T env B (fun g => d g i (a g)).
Proof.
  intros G V T env A B I d i a D H.
  exact (Supply_apply G V T env A (fun g _ => B g) _ a
    (Supply_field G V T env I (fun g _ => A g -> B g) d i D) H).
Qed.

Theorem supplied_field_instance : forall (G D I : Type)
    (B : G -> I -> Type) (d : forall g i, B g i) (i : I)
    (s : D -> G) (P : forall g, B g i -> Prop) x,
    component_projection (exists y, P (s x) y)
      ((exists y, P (s x) y) \/ P (s x) (d (s x) i)).
Proof. intros. apply CP_some with (a := d (s x) i). constructor. Qed.

Theorem supplied_instances : forall (G : Type) (A : G -> Type) (x : forall g, A g)
    (P : forall g, A g -> Prop) g,
    component_projection (exists y, P g y) ((exists y, P g y) \/ P g (x g)) /\
    component_projection (forall y, P g y) ((forall y, P g y) /\ P g (x g)).
Proof.
  intros G A x P g. split.
  - apply CP_some with (a := x g). constructor.
  - apply CP_all with (a := x g). constructor.
Qed.

Theorem component_projection_pair : forall (G D : Type) (s : D -> G)
    (A : G -> Type) (B : forall g, A g -> Type)
    (p : forall g, {a : A g & B g a}) (P : forall g a, B g a -> Prop) d,
    let g := s d in let a := projT1 (p g) in let b := projT2 (p g) in
    component_projection (exists i x, P g i x)
      ((exists i x, P g i x) \/ ((exists x, P g a x) \/ P g a b)) /\
    component_projection (forall i x, P g i x)
      ((forall i x, P g i x) /\ ((forall x, P g a x) /\ P g a b)).
Proof.
  intros G D s A B p P d g a b. split.
  - apply CP_some with (a := a). apply CP_some with (a := b). constructor.
  - apply CP_all with (a := a). apply CP_all with (a := b). constructor.
Qed.

Example accepted_identity :
  structural (@EImpI certificate PFalse (@EHyp certificate 0)) = true.
Proof. reflexivity. Qed.

(* SCHEMA-021. The bound is on the encoded offset. The arbitrary
   valuation itself is a natural, including for a symbolic successor. *)
Definition level_value (rho : nat -> nat) (base : option nat) (offset : nat) :=
  match base with
  | Some i => rho i + offset
  | None => offset
  end.

Definition level_add (i j : nat) :=
  if Nat.leb (i + j) 255 then Some (i + j) else None.

Theorem level_substitution : forall rho b i j k,
  level_add i j = Some k ->
  k <= 255 /\ level_value rho b k = level_value rho b i + j.
Proof.
  intros rho b i j k E. unfold level_add in E.
  destruct (Nat.leb (i+j) 255) eqn:B; try discriminate.
  inversion E. subst k. split.
  - now apply Nat.leb_le.
  - destruct b; cbn [level_value]; auto using Nat.add_assoc.
Qed.

Theorem universe_successor : forall rho b i k,
  level_add i 1 = Some k ->
  level_value rho b k = S (level_value rho b i) /\
  level_value rho b k <> level_value rho b i.
Proof.
  intros rho b i k E.
  destruct (level_substitution rho b i 1 k E) as [_ R].
  rewrite R, Nat.add_1_r. split; [reflexivity|].
  intro H. exact (Nat.neq_succ_diag_r _ (eq_sym H)).
Qed.

Example refused_level_overflow : level_add 255 1 = None.
Proof. reflexivity. Qed.

(* Positions start at the outermost slot. Weakening an actual beneath a
   quantifier leaves its captured prefix alone and moves its own binders. *)
Definition weaken_slot (prefix extra i : nat) :=
  if Nat.ltb i prefix then i else prefix + extra + (i - prefix).

Theorem weaken_lookup : forall (A : Type) (captured extra local : list A) i,
  nth_error (captured ++ extra ++ local)
    (weaken_slot (length captured) (length extra) i) =
  nth_error (captured ++ local) i.
Proof.
  intros A captured extra local i. unfold weaken_slot.
  destruct (Nat.ltb i (length captured)) eqn:H.
  - apply Nat.ltb_lt in H. now rewrite !nth_error_app1 by assumption.
  - apply Nat.ltb_ge in H.
    rewrite !nth_error_app2 by lia.
    f_equal. lia.
Qed.

(* In a saturated call the ordered vector is computed entirely in the
   caller. It enters the body in a single step after its lexical prefix. *)
Definition beta_environment {A B} (captured : list A) (rho : B)
    (args : list (B -> A)) := captured ++ map (fun f => f rho) args.

Theorem beta_actual : forall (A B : Type) (captured : list A) (rho : B)
    (args : list (B -> A)) i f,
  nth_error args i = Some f ->
  nth_error (beta_environment captured rho args) (length captured + i) = Some (f rho).
Proof.
  intros A B captured rho args i f H. unfold beta_environment.
  rewrite nth_error_app2 by lia.
  replace (length captured + i - length captured) with i by lia.
  now rewrite nth_error_map, H.
Qed.

Theorem beta_captured : forall (A B : Type) (captured : list A) (rho : B)
    (args : list (B -> A)) i, i < length captured ->
  nth_error (beta_environment captured rho args) i = nth_error captured i.
Proof. intros. unfold beta_environment. now apply nth_error_app1. Qed.

(* A dictionary supplies one value at each declared type, in order.
   The dictionary and index are both fixed in the conclusion. *)
Theorem projection_typed : forall (T V : Type) (has_type : T -> V -> Prop)
    (fields : list T) (dictionary : list V),
    Forall2 has_type fields dictionary ->
    forall i t, nth_error fields i = Some t ->
      exists v, nth_error dictionary i = Some v /\ has_type t v.
Proof.
  intros T V has_type fields dictionary H. induction H as [|a b xs ys Hab H IH].
  - intros [|i] t E; discriminate.
  - intros [|i] t E.
    + cbn in E. inversion E. subst. exists b. auto.
    + exact (IH i t E).
Qed.

Theorem projected_congruence : forall (D A B : Type) (field : D -> A -> B) d x y,
    x = y -> field d x = field d y.
Proof. intros D A B field d x y ->. reflexivity. Qed.

(* SCHEMA-025/026. Restricted domains supply a guard at introduction.
   No selection function or default inhabitant enters this equivalence. *)
Theorem domain_introduction : forall (A : Type) (D P : A -> Prop),
    (forall x : {a : A | D a}, P (proj1_sig x)) <-> (forall a, D a -> P a).
Proof.
  intros A D P. split.
  - intros H a d. exact (H (exist D a d)).
  - intros H [a d]. exact (H a d).
Qed.

Theorem finite_empty : forall x : {n : nat | n < 0}, False.
Proof. intros [n L]. exact (Nat.nlt_0_r n L). Qed.

(* Full equivalences allow the simplification in either polarity, even
   under an iff. The predicate retains its original, possibly empty type. *)
Theorem finite_empty_quantifiers : forall P : {n : nat | n < 0} -> Prop,
    ((forall i, P i) <-> True) /\ ((exists i, P i) <-> False).
Proof.
  intro P. split; split.
  - intros _. exact I.
  - intros _ i. destruct (finite_empty i).
  - intros [i _]. exact (finite_empty i).
  - contradiction.
Qed.

Definition sized (A : Type) (n : nat) := {xs : list A | length xs = n}.
Definition transport_size {A : Type} {i j : nat} (xs : sized A i) (h : i = j) : sized A j :=
  exist _ (proj1_sig xs) (eq_trans (proj2_sig xs) h).

Theorem transport_checked : forall (A : Type) (i j : nat) (xs : sized A i) (h : i = j),
    let ys := transport_size xs h in
    proj1_sig ys = proj1_sig xs /\ length (proj1_sig ys) = j.
Proof.
  intros A i j xs h ys. split.
  - reflexivity.
  - exact (proj2_sig ys).
Qed.

Theorem second_sized : forall (A : Type) (p : {n : nat & sized A n}),
    length (proj1_sig (projT2 p)) = projT1 p.
Proof. intros A p. exact (proj2_sig (projT2 p)). Qed.

Theorem sequence_witness : forall (A : Type) (xs : list A) (i : nat),
    i < length xs -> exists a, nth_error xs i = Some a.
Proof.
  intros A xs i L. apply nth_error_Some in L.
  destruct (nth_error xs i) as [a|].
  - now exists a.
  - contradiction.
Qed.

Theorem membership_witness : forall (K V : Type) (m : K -> option V) k,
    (exists v, m k = Some v) -> forall k', k = k' -> exists v, m k' = Some v.
Proof. intros K V m k H k' <-. exact H. Qed.

Theorem restricted_replay : forall atom C (M : model C) p e
    (A : Type) (domain claim : A -> Prop),
    uniform p e = true -> bounded_kernel_check C p e = true ->
    (body atom p -> forall a, domain a -> claim a) ->
    forall a : {x : A | domain x}, claim (proj1_sig a).
Proof.
  intros atom C M p e A D Q U E R.
  apply (proj2 (domain_introduction A D Q)).
  exact (R (proj2 (typed_replay_sound atom C M p e U E))).
Qed.

(* SCHEMA-003,009. Each argument is typed in the already instantiated
   telescope. There is no common carrier or observation-based cast. *)
Section DependentCalls.
Context {I J : Type} (F : I -> Type) (R : forall i, F i -> Type).

Definition specialize_family (s : J -> I) (j : J) : Type := F (s j).

Definition specialize_pi (f : forall i (x : F i), R i x)
    (s : J -> I) (a : forall j, specialize_family s j) (j : J) :
    R (s j) (a j) := f (s j) (a j).

Theorem dependent_beta : forall f s a j,
    specialize_pi f s a j = f (s j) (a j).
Proof. reflexivity. Qed.

Theorem family_composition : forall (K : Type) (s : J -> I) (t : K -> J) (k : K),
    specialize_family s (t k) = F (s (t k)).
Proof. reflexivity. Qed.

Theorem dependent_instantiation : forall
    (H Q : forall i (x : F i), R i x -> Prop) (f : forall i (x : F i), R i x),
    (forall i x, H i x (f i x) -> Q i x (f i x)) ->
    forall (s : J -> I) (a : forall j, specialize_family s j) j,
    H (s j) (a j) (specialize_pi f s a j) ->
    Q (s j) (a j) (specialize_pi f s a j).
Proof. intros H Q f law s a j. exact (law (s j) (a j)). Qed.
End DependentCalls.

(* SCHEMA-009,022,026. Both ends of a returned signature are
   specialized at one index. No equality on operations is assumed. *)
Theorem indexed_return_substitution : forall G V T env (I : G -> Type)
    (A B : forall g, I g -> Type) (f : forall g i, A g i -> B g i)
    (k : forall g, I g) (a : forall g, A g (k g)) (D : Type) (s : D -> G),
    supplied G V T env (fun g => forall i, A g i -> B g i) f ->
    supplied G V T env I k ->
    supplied G V T env (fun g => A g (k g)) a ->
    supplied D V (fun i d => T i (s d)) (fun i d => env i (s d))
      (fun d => B (s d) (k (s d))) (fun d => f (s d) (k (s d)) (a (s d))).
Proof.
  intros G V T env I A B f k a D s F K X.
  exact (supplied_substitution G V T env (fun g => B g (k g)) _
    (supplied_reapplication G V T env I A (fun g i _ => B g i) f k a F K X) D s).
Qed.

Theorem indexed_operation_substitution : forall G V T env (I : G -> Type)
    (A B C : forall g, I g -> Type)
    (f : forall g i, (A g i -> B g i) -> A g i -> C g i)
    (k : forall g, I g) (op : forall g, A g (k g) -> B g (k g))
    (a : forall g, A g (k g)) (D : Type) (s : D -> G),
    supplied G V T env (fun g => forall i, (A g i -> B g i) -> A g i -> C g i) f ->
    supplied G V T env I k ->
    supplied G V T env (fun g => A g (k g) -> B g (k g)) op ->
    supplied G V T env (fun g => A g (k g)) a ->
    supplied D V (fun i d => T i (s d)) (fun i d => env i (s d))
      (fun d => C (s d) (k (s d))) (fun d => f (s d) (k (s d)) (op (s d)) (a (s d))).
Proof.
  intros G V T env I A B C f k op a D s F K O X.
  pose proof (supplied_reapplication G V T env I (fun g i => A g i -> B g i)
    (fun g i _ => A g i -> C g i) f k op F K O) as H.
  exact (supplied_substitution G V T env (fun g => C g (k g)) _
    (Supply_apply G V T env (fun g => A g (k g)) (fun g _ => C g (k g)) _ a H X) D s).
Qed.

Theorem indexed_return_instance : forall (I : Type) (A B : I -> Type)
    (f : forall i, A i -> B i) (P : forall i, B i -> Prop) i (a : A i),
    component_projection (exists y, P i y) ((exists y, P i y) \/ P i (f i a)).
Proof. intros. apply CP_some with (a := f i a). constructor. Qed.

(* A type argument inferred inside a Pi or Sigma may mention the
   caller's slots, never an index introduced by that signature. Number
   opened locals after the caller. The ordered references include
   every occurrence, even indices below nested family applications. *)
Definition outer_component (width : nat) (refs : list nat) : bool :=
  forallb (fun i => i <? width) refs.

Theorem component_weakening : forall (A : Type) (outer locals : list A) refs,
    outer_component (length outer) refs = true ->
    map (nth_error (outer ++ locals)) refs = map (nth_error outer) refs.
Proof.
  intros A outer locals refs H. unfold outer_component in H.
  rewrite forallb_forall in H. apply map_ext_in. intros i Hi.
  apply nth_error_app1. apply Nat.ltb_lt. exact (H i Hi).
Qed.

Theorem component_inference : forall (A : Type) (outer : list A) refs
    (interpret_type : list (option A) -> Type)
    (claim : Type -> Prop),
    outer_component (length outer) refs = true ->
    claim (interpret_type (map (nth_error outer) refs)) ->
    forall locals, claim (interpret_type (map (nth_error (outer ++ locals)) refs)).
Proof.
  intros A outer refs T P scoped proof locals.
  rewrite (component_weakening A outer locals refs scoped). exact proof.
Qed.

Theorem component_escape : forall width refs i,
    In i refs -> width <= i -> outer_component width refs = false.
Proof.
  intros width refs i found local. unfold outer_component.
  destruct (forallb _ _) eqn:E; [|reflexivity].
  rewrite forallb_forall in E. specialize (E i found).
  apply Nat.ltb_lt in E. lia.
Qed.

(* SCHEMA-026, EXISTS-004/005. Instantiations are consequences of a
   universal, never its justification. A supplied witness is sufficient
   for an existential, including when there are no other actuals. *)
Theorem universal_instances : forall (A : Type) (P : A -> Prop) (xs : list A),
    (forall x, P x) <-> (forall x, P x) /\ Forall P xs.
Proof.
  intros A P xs. split.
  - intro H. split; [exact H|]. apply Forall_forall. intros x _. apply H.
  - intros [H _]. exact H.
Qed.

Theorem existential_instances : forall (A : Type) (P : A -> Prop) (xs : list A),
    (exists x, P x) <-> (exists x, P x) \/ Exists P xs.
Proof.
  intros A P xs. split.
  - now left.
  - intros [H|H]; [exact H|]. apply Exists_exists in H.
    destruct H as [x [_ H]]. now exists x.
Qed.

Theorem eliminate_fresh : forall (A : Type) (D P : A -> Prop) (Q : Prop),
    ((exists x, D x /\ P x) -> Q) <-> (forall x, D x -> P x -> Q).
Proof.
  intros A D P Q. split.
  - intros H x d p. apply H. exists x. auto.
  - intros H [x [d p]]. exact (H x d p).
Qed.

Theorem quantify_right : forall (A : Type) (D Q : A -> Prop) (P : Prop),
    (P -> forall x, D x -> Q x) <-> (forall x, D x -> P -> Q x).
Proof.
  intros A D Q P. split.
  - intros H x d p. exact (H p x d).
  - intros H p x d. exact (H x d p).
Qed.

(* A common context after opening a premise. Independent conjuncts
   choose separate witnesses. A later witness may depend on an outer
   one, including through its domain condition. *)
Inductive witness_block : Prop -> forall I : Type, (I -> Prop) -> Prop :=
| WB_keep (P : Prop) : witness_block P unit (fun _ => P)
| WB_and P Q I J (L : I -> Prop) (R : J -> Prop) :
    witness_block P I L -> witness_block Q J R ->
    witness_block (P /\ Q) (I * J)%type (fun ij => L (fst ij) /\ R (snd ij))
| WB_some (A : Type) (D P : A -> Prop) (I : A -> Type)
    (R : forall x, I x -> Prop) :
    (forall x, witness_block (P x) (I x) (R x)) ->
    witness_block (exists x, D x /\ P x) {x : A & I x}
      (fun xi => D (projT1 xi) /\ R (projT1 xi) (projT2 xi)).

Theorem witness_block_sound : forall P I R,
    witness_block P I R -> (P <-> exists i, R i).
Proof.
  intros P I R W. induction W as [P|P Q I J L R _ IH _ JH|A D P I R _ IH].
  - split; [intro H; now exists tt|intros [_ H]; exact H].
  - split.
    + intros [p q]. apply IH in p. apply JH in q.
      destruct p as [i l], q as [j r]. now exists (i,j).
    + intros [[i j] [l r]]. split; [apply IH; now exists i|apply JH; now exists j].
  - split.
    + intros [x [d p]]. apply (IH x) in p. destruct p as [i r].
      now exists (existT I x i).
    + intros [[x i] [d r]]. exists x. split; [exact d|apply (IH x); now exists i].
Qed.

Theorem witness_block_fresh : forall P I R (Q : Prop),
    witness_block P I R -> ((P -> Q) <-> (forall i, R i -> Q)).
Proof.
  intros P I R Q W. rewrite (witness_block_sound _ _ _ W).
  split; [intros H i r; apply H; now exists i|intros H [i r]; exact (H i r)].
Qed.

(* A helper is checked pointwise over its own telescope. In particular
   an application cannot replace the premise for a discarded argument. *)
Theorem expand_definition : forall (G D : Type) (B : G -> Type)
    (admissible : G -> Prop) (body : forall g, B g)
    (meaning : forall g, B g -> Prop),
    (forall g, admissible g -> meaning g (body g)) ->
    forall (arguments : D -> G) d, admissible (arguments d) ->
    meaning (arguments d) (body (arguments d)).
Proof. intros G D B A b M H f d. exact (H (f d)). Qed.

Definition choose_value {G T : Type} (guard : G -> bool) (x y : G -> T) (g : G) :=
  if guard g then x g else y g.

Theorem choose_defined : forall (G T : Type) (P : G -> T -> Prop)
    (guard : G -> bool) (x y : G -> T),
    (forall g, guard g = true -> P g (x g)) ->
    (forall g, guard g = false -> P g (y g)) ->
    forall g, P g (choose_value guard x y g).
Proof.
  intros G T P b x y L R g. unfold choose_value.
  destruct (b g) eqn:E; [apply L|apply R]; assumption.
Qed.

Theorem choose_substitution : forall (G D T : Type) (b : G -> bool)
    (x y : G -> T) (s : D -> G) d,
    choose_value b x y (s d) =
    choose_value (fun i => b (s i)) (fun i => x (s i)) (fun i => y (s i)) d.
Proof. reflexivity. Qed.

(* SCHEMA-007, SCHEMA-032. A nominal enumeration carries an in-range
   constructor, a chain carries its predecessor only in the step arm. *)
Section InductiveReplay.
  Context {G D T : Type}.

  Definition enumerate_arm {R : Type} {n : nat} (branches : forall i : nat, i < n -> R)
      (x : {i : nat | i < n}) : R :=
    match x with exist _ i h => branches i h end.

  Theorem enumeration_elimination : forall n (P : T -> Prop)
      (branches : forall i : nat, i < n -> T),
      (forall i h, P (branches i h)) ->
      forall x, P (enumerate_arm branches x).
  Proof. intros n P branches H [i h]. exact (H i h). Qed.

  Theorem enumeration_identity : forall n (x : {i : nat | i < n}),
      enumerate_arm (fun i h => exist (fun j => j < n) i h) x = x.
  Proof. intros n [i h]. reflexivity. Qed.

  Definition chain_arm (base : G -> T) (step : G -> nat -> T) g x :=
    match x with 0 => base g | S k => step g k end.

  Theorem chain_elimination : forall (base : G -> T) (step : G -> nat -> T)
      (P : G -> nat -> T -> Prop),
      (forall g, P g 0 (base g)) ->
      (forall g k, P g (S k) (step g k)) ->
      forall g x, P g x (chain_arm base step g x).
  Proof. intros b s P B S' g [|k]; [apply B|apply S']. Qed.

  Theorem chain_substitution : forall (b : G -> T) (s : G -> nat -> T)
      (f : D -> G) d k,
      chain_arm b s (f d) (S k) = (fun i p => s (f i) p) d k.
  Proof. reflexivity. Qed.

  Theorem chain_constructor_equality : forall i j, S i = S j <-> i = j.
  Proof. split; congruence. Qed.

  (* Reconstruct all branches of the same sequent, including its
     hypotheses. The free successor field carries no proof at k. *)
  Theorem chain_cases : forall (H P : G -> nat -> Prop),
      (forall g, H g 0 -> P g 0) ->
      (forall g k, H g (S k) -> P g (S k)) ->
      forall g x, H g x -> P g x.
  Proof. intros H P B S' g [|k]; [apply B|apply S']. Qed.

  Theorem enumeration_cases : forall n (H P : G -> {i : nat | i < n} -> Prop),
      (forall g i (h : i < n), H g (exist _ i h) -> P g (exist _ i h)) ->
      forall g x, H g x -> P g x.
  Proof. intros n H P branches g [i h]. exact (branches g i h). Qed.

  Theorem cases_substitution : forall (H P : G -> T -> Prop) (s : D -> G) (v : D -> T),
      (forall g x, H g x -> P g x) -> forall d, H (s d) (v d) -> P (s d) (v d).
  Proof. intros H P s v cases d. exact (cases (s d) (v d)). Qed.
End InductiveReplay.

(* SCHEMA-012, SCHEMA-039, SCHEMA-040. Concrete goals never contain
   abstract tokens, uninterpreted functions or machine arithmetic. *)
Definition scalar_sort (t : ty) : bool :=
  match t with TInt 0 true | TInt 1 false => true | _ => false end.

Fixpoint scalar_term (t : term) : bool :=
  match t with
  | Var _ => true
  | Lit w s _ => scalar_sort (TInt w s)
  | Prim _ w s xs => scalar_sort (TInt w s) &&
      (fix args (ts : list term) : bool :=
         match ts with [] => true | x :: tail => scalar_term x && args tail end) xs
  | _ => false
  end.

Fixpoint scalar_goal (p : prop) : bool :=
  match p with
  | PEq t x y => scalar_sort t && scalar_term x && scalar_term y
  | PAll t q => scalar_sort t && scalar_goal q
  | PEx (TInt 0 true) q => scalar_goal q
  | PImp a b | PAnd a b | POr a b => scalar_goal a && scalar_goal b
  | PFalse => true
  | PEx _ _ => false
  end.

Theorem scalar_excludes_tokens : forall id fields p,
    scalar_goal (PAll (TValue id fields) p) = false.
Proof. reflexivity. Qed.

From Stdlib Require Import ZArith.
Theorem natural_witness_projection : forall (P : Z -> Prop),
    (exists n : nat, P (Z.of_nat n)) <-> (exists z : Z, (0 <= z)%Z /\ P z).
Proof.
  intro P. split.
  - intros [n E]. exists (Z.of_nat n). split; [lia|exact E].
  - intros [z [L E]]. exists (Z.to_nat z). now rewrite Z2Nat.id.
Qed.

Theorem finite_index_projection : forall (n : nat) (P : Z -> Prop),
    (exists i : {k : nat | (k < n)%nat}, P (Z.of_nat (proj1_sig i))) <->
    (exists z : Z, ((0 <= z)%Z /\ (z < Z.of_nat n)%Z) /\ P z).
Proof.
  intros n P. split.
  - intros [[k H] E]. exists (Z.of_nat k). cbn in E. split; [lia|exact E].
  - intros [z [[L H] E]].
    assert (B : (Z.to_nat z < n)%nat) by lia.
    exists (exist (fun k => (k < n)%nat) (Z.to_nat z) B).
    cbn. now rewrite Z2Nat.id.
Qed.

(* SCHEMA-010,026,031. All finite fibers carry the bound in the
   environment of the application, including under substitution. *)
Definition finite_fiber (n : nat) := {i : nat | (i < n)%nat}.

Theorem finite_replay_substitution : forall (G D : Type) (n : G -> nat)
    (s : D -> G) d, specialize_family (fun g => finite_fiber (n g)) s d =
      finite_fiber ((fun x => n (s x)) d).
Proof. reflexivity. Qed.

Theorem finite_replay_pi : forall (G D : Type) (n : G -> nat)
    (m : forall g, finite_fiber (n g) -> nat)
    (f : forall g i, finite_fiber (m g i)) (s : D -> G)
    (a : forall d, finite_fiber (n (s d))) d,
    (proj1_sig (f (s d) (a d)) < m (s d) (a d))%nat.
Proof. intros. apply proj2_sig. Qed.

Theorem finite_replay_sigma : forall (A : Type) (n : A -> nat)
    (p : {x : A & finite_fiber (n x)}),
    (proj1_sig (projT2 p) < n (projT1 p))%nat.
Proof. intros. apply proj2_sig. Qed.

Theorem finite_replay_empty : forall (n : nat) (P : finite_fiber n -> Prop),
    n = 0%nat -> ((forall i, P i) <-> True) /\ ((exists i, P i) <-> False).
Proof. intros n P E. subst n. apply finite_empty_quantifiers. Qed.

(* SCHEMA-010,026. These equations may be used under an implication
   or on either side of an equivalence. In the constant cases there
   is a single Q for the whole fiber, independent of the index. *)
Theorem finite_symbolic_constant : forall n (Q : Prop),
    ((forall _ : finite_fiber n, Q) <-> n = 0%nat \/ Q) /\
    ((exists _ : finite_fiber n, Q) <-> n <> 0%nat /\ Q).
Proof.
  intros [|n] Q.
  - destruct (finite_empty_quantifiers (fun _ => Q)) as [U E].
    unfold finite_fiber. tauto.
  - assert (H : (0 < S n)%nat) by lia.
    pose (z := exist (fun i => (i < S n)%nat) 0%nat H).
    split; split.
    + intro A. right. apply (A z).
    + intros [D|A] i; [discriminate|assumption].
    + intros [i A]. split; [discriminate|assumption].
    + intros [_ A]. now exists z.
Qed.

Inductive finite_projection : Prop -> Prop -> Prop :=
| FP_same (P : Prop) : finite_projection P P
| FP_positive (n : nat) : finite_projection (0 < n)%nat (n <> 0%nat)
| FP_upper (n : nat) : finite_projection (n <= 0)%nat (n = 0%nat)
| FP_below_one (n : nat) : finite_projection (n < 1)%nat (n = 0%nat)
| FP_at_least_one (n : nat) : finite_projection (1 <= n)%nat (n <> 0%nat)
| FP_zero : finite_projection (0%nat = 0%nat) True
| FP_nonzero (n : nat) : finite_projection (S n = 0%nat) False
| FP_and P Q R S : finite_projection P Q -> finite_projection R S ->
    finite_projection (P /\ R) (Q /\ S)
| FP_or P Q R S : finite_projection P Q -> finite_projection R S ->
    finite_projection (P \/ R) (Q \/ S)
| FP_imp P Q R S : finite_projection P Q -> finite_projection R S ->
    finite_projection (P -> R) (Q -> S)
| FP_iff P Q R S : finite_projection P Q -> finite_projection R S ->
    finite_projection (P <-> R) (Q <-> S)
| FP_all (A : Type) (P Q : A -> Prop) : (forall i, finite_projection (P i) (Q i)) ->
    finite_projection (forall i, P i) (forall i, Q i)
| FP_some (A : Type) (P Q : A -> Prop) : (forall i, finite_projection (P i) (Q i)) ->
    finite_projection (exists i, P i) (exists i, Q i)
| FP_guard_all n (P : finite_fiber n -> Prop) :
    finite_projection (forall i, P i) (n = 0%nat \/ forall i, P i)
| FP_guard_some n (P : finite_fiber n -> Prop) :
    finite_projection (exists i, P i) (n <> 0%nat /\ exists i, P i)
| FP_const_all n (Q : Prop) :
    finite_projection (forall _ : finite_fiber n, Q) (n = 0%nat \/ Q)
| FP_const_some n (Q : Prop) :
    finite_projection (exists _ : finite_fiber n, Q) (n <> 0%nat /\ Q)
| FP_trans P Q R : finite_projection P Q -> finite_projection Q R ->
    finite_projection P R.

Theorem finite_symbolic_sound : forall P Q, finite_projection P Q -> (P <-> Q).
Proof.
  intros P Q F. induction F; try tauto.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - split; intros D i; apply H0, D.
  - split; intros [i D]; exists i; apply H0, D.
  - split; [now right|]. intros [Z|H]; [|assumption].
    apply (proj2 (proj1 (finite_replay_empty n P Z))). exact I.
  - split; [|tauto]. intros H. split; [|assumption].
    intro Z. exact (proj1 (proj2 (finite_replay_empty n P Z)) H).
  - exact (proj1 (finite_symbolic_constant n Q)).
  - exact (proj2 (finite_symbolic_constant n Q)).
Qed.

(* SCHEMA-026. Compose projections without assuming a recovery function
   for each complete leaf. Only the final token interpretation varies
   with the local valuation. The goal Q cannot depend on a witness i. *)
Inductive combined : Prop -> prop -> Prop :=
| CB_leaf P p atom : component_projection P (interpret atom p) -> combined P p
| CB_finite P Q p : finite_projection P Q -> combined Q p -> combined P p
| CB_split P L R l r : branch_split P L R ->
    combined L l -> combined R r -> combined P (PAnd l r)
| CB_all (A : Type) (P : A -> Prop) p :
    (forall x, combined (P x) p) -> combined (forall x, P x) p
| CB_open H I R (Q : Prop) p : witness_block H I R ->
    (forall i, combined (R i -> Q) p) -> combined (H -> Q) p.

Theorem combined_sound : forall P p, combined P p ->
    (forall atom, interpret atom p) -> P.
Proof.
  intros P p C. induction C as [P p atom E|P Q p F _ IH|P L R l r S _ IL _ IR|
    A P p _ IH|H I R Q p W _ IH]; intro V.
  - apply (proj2 (component_projection_sound _ _ E)). apply V.
  - apply (proj2 (finite_symbolic_sound _ _ F)). exact (IH V).
  - apply (proj2 (branch_split_sound _ _ _ S)). split.
    + apply IL. intro a. exact (proj1 (V a)).
    + apply IR. intro a. exact (proj2 (V a)).
  - intro x. exact (IH x V).
  - apply (proj2 (witness_block_fresh _ _ _ Q W)). intro i. exact (IH i V).
Qed.

Theorem combined_substitution : forall (G D : Type) (s : D -> G)
    (P : G -> Prop) p, (forall g, combined (P g) p) ->
    (forall atom, interpret atom p) -> forall d, P (s d).
Proof. intros G D s P p C V d. exact (combined_sound _ _ (C (s d)) V). Qed.

Theorem finite_symbolic_scope : forall (G D : Type) (s : D -> G)
    (n : G -> nat) (P : forall g, finite_fiber (n g) -> Prop) (Q : G -> Prop),
    (forall g i, finite_projection (P g i) (Q g)) ->
    forall d, finite_projection (exists i, P (s d) i) (n (s d) <> 0%nat /\ Q (s d)) /\
              finite_projection (forall i, P (s d) i) (n (s d) = 0%nat \/ Q (s d)).
Proof.
  intros G D s n P Q A d. split.
  - eapply FP_trans; [|apply FP_const_some]. apply FP_some. exact (A (s d)).
  - eapply FP_trans; [|apply FP_const_all]. apply FP_all. exact (A (s d)).
Qed.

Theorem finite_symbolic_checked : forall atom C (M : model C) p e P,
    uniform p e = true -> bounded_kernel_check C p e = true ->
    finite_projection P (body atom p) -> P.
Proof.
  intros atom C M p e P U E F.
  apply (proj2 (finite_symbolic_sound _ _ F)).
  exact (proj2 (typed_replay_sound atom C M p e U E)).
Qed.

(* This is the emitted core proposition. Its upper term is in the outer
   scope. Both comparisons and the property refer to the very same Var 0. *)
Definition finite_exists (upper : term) (property : prop) :=
  PEx (TInt 0 true)
    (PAnd (PAnd
      (PEq (TInt 1 false) (Prim OLe 0 true [Lit 0 true 0; Var 0]) (Lit 1 false 1))
      (PEq (TInt 1 false) (Prim OLt 0 true [Var 0; Syntax.shift 1 0 upper]) (Lit 1 false 1)))
      property).

Section FiniteReplay.
  Context (A : Type) (I : interp A).
  Theorem finite_replay_guard : forall rho upper n property,
      eval A I rho upper = VZ (Z.of_nat n) ->
      (holds A I rho (finite_exists upper property) <->
       exists i : finite_fiber n, holds A I (VZ (Z.of_nat (proj1_sig i)) :: rho) property).
  Proof.
    intros rho upper n property H.
    unfold finite_fiber.
    rewrite (finite_index_projection n (fun z => holds A I (VZ z :: rho) property)).
    assert (bounds : forall z : Z,
        (b2v A (0 <=? z)%Z = VZ 1 /\
         b2v A (z <? zv A (eval A I (VZ z :: rho) (Syntax.shift 1 0 upper)))%Z = VZ 1)
        <-> (0 <= z < Z.of_nat n)%Z).
    { intro z. rewrite eval_shift by lia. cbn [firstn skipn app Nat.add].
      rewrite H. cbn [zv]. unfold b2v.
      destruct (Z.leb_spec 0 z), (Z.ltb_spec z (Z.of_nat n));
        split; intros [L R]; split; try reflexivity; try discriminate; lia. }
    split.
    - intros [v [[z [-> _]] [B P]]]. exists z. split; [apply bounds | ]; assumption.
    - intros [z [B P]]. exists (VZ z). split.
      + exists z. split; [reflexivity | exact Logic.I].
      + split; [apply bounds | ]; assumption.
  Qed.

  (* Only universal specialization and discharge of actual premises can
     expose a witness obligation below the top-level telescope. *)
  Inductive finite_prefix : list (val A) -> prop -> list (val A) -> prop -> Prop :=
  | fp_here : forall rho p, finite_prefix rho p rho p
  | fp_all : forall rho t p v env q,
      dom A I t v -> finite_prefix (v :: rho) p env q ->
      finite_prefix rho (PAll t p) env q
  | fp_imp : forall rho h p env q,
      holds A I rho h -> finite_prefix rho p env q ->
      finite_prefix rho (PImp h p) env q.

  Theorem finite_replay_prefix : forall rho p env q,
      finite_prefix rho p env q -> holds A I rho p -> holds A I env q.
  Proof. intros rho p env q F. induction F; simpl; auto. Qed.
End FiniteReplay.

Theorem finite_replay_checked : forall C (M : model C) p e rho upper n property,
    bounded_kernel_check C p e = true ->
    finite_prefix (m_carrier C M) (m_interp C M) [] p rho (finite_exists upper property) ->
    eval (m_carrier C M) (m_interp C M) rho upper = VZ (Z.of_nat n) ->
    exists i : finite_fiber n,
      holds (m_carrier C M) (m_interp C M) (VZ (Z.of_nat (proj1_sig i)) :: rho) property.
Proof.
  intros C M p e rho upper n property E F B.
  apply (proj1 (finite_replay_guard _ _ _ _ _ property B)).
  exact (finite_replay_prefix _ _ _ _ _ _ F (bounded_kernel_sound C M p e E)).
Qed.

(* EXISTS-003. Any k excluded positions leave an index available in
   an interval of length k+1, even if several exclusions coincide.
   Search must still provide the actual witness and its entire proof. *)
Theorem finite_selector : forall (blocked : list nat) start,
    exists i, (start <= i <= start + length blocked)%nat /\ ~ In i blocked.
Proof.
  intros blocked start.
  assert (choose : forall xs : list nat, incl xs blocked \/
            exists i, In i xs /\ ~ In i blocked).
  { induction xs as [|x xs IH].
    - left. intros y H. inversion H.
    - destruct (in_dec Nat.eq_dec x blocked) as [B|B].
      + destruct IH as [S|[i [P N]]].
        * left. intros y [<-|H]; auto.
        * right. exists i. split; [now right|exact N].
      + right. exists x. split; [now left|exact B]. }
  destruct (choose (seq start (S (length blocked)))) as [all|[i [P N]]].
  - pose proof (NoDup_incl_length (seq_NoDup _ _) all) as L.
    rewrite length_seq in L. lia.
  - exists i. apply in_seq in P. split; [lia|exact N].
Qed.

Theorem finite_selector_universal : forall (n : nat) (P Q : finite_fiber n -> Prop),
    (forall i, P i) -> (exists i, Q i) -> exists i, P i /\ Q i.
Proof. intros n P Q H [i E]. exists i. auto. Qed.

(* A previously proved property at every argument can be discharged
   under a conjunction, without enumerating the domain or deciding P.
   The same argument supplies all conjuncts, including further ones. *)
Theorem selector_conjunct : forall (A : Type) (P Q R : A -> Prop),
    (forall i, P i) -> (forall i, Q i -> R i) ->
    (exists i, Q i) -> exists i, P i /\ R i.
Proof. intros A P Q R H F [i E]. exists i. auto. Qed.

(* RFC 0052. Only observations in the enclosing telescope may shift
   unchanged. A dependent property uses an actual of the same fiber. *)
Theorem witness_observation : forall (G A : Type) (terms : list (G -> A)) g i f (v : A),
    nth_error terms i = Some f ->
    nth_error (v :: observations terms g) (S i) = Some (f g).
Proof. intros. cbn. now apply observation_slot. Qed.

Theorem witness_specialization : forall (G A : Type) (P : G -> A -> Prop) (t : G -> A)
    (D : Type) (s : D -> G) d i,
    i = t (s d) /\ P (s d) (t (s d)) -> P (s d) i.
Proof. intros G A P t D s d i [-> T]. exact T. Qed.

Theorem witness_fiber_injective : forall n (i t : finite_fiber n),
    proj1_sig i = proj1_sig t -> i = t.
Proof.
  intros n [i hi] [j hj] E. cbn in E. subst j.
  f_equal. apply Peano_dec.le_unique.
Qed.

Theorem witness_fiber_checked : forall C (M : model C) p e rho upper n property
    (t : finite_fiber n) (P : finite_fiber n -> Prop),
    bounded_kernel_check C p e = true ->
    finite_prefix (m_carrier C M) (m_interp C M) [] p rho (finite_exists upper property) ->
    eval (m_carrier C M) (m_interp C M) rho upper = VZ (Z.of_nat n) ->
    (forall i : finite_fiber n,
      holds (m_carrier C M) (m_interp C M) (VZ (Z.of_nat (proj1_sig i)) :: rho) property ->
      proj1_sig i = proj1_sig t /\ P t) ->
    exists i, P i.
Proof.
  intros C M p e rho upper n property t P E F B R.
  destruct (finite_replay_checked C M p e rho upper n property E F B) as [i H].
  destruct (R i H) as [L T]. exists i. now rewrite (witness_fiber_injective n i t L).
Qed.

(* SCHEMA-010, SCHEMA-029. A restricted value is its carrier element: the
   predicate restricts the domain and contributes no data. When its evidence
   is unique, as for a finite bound, two values of one restricted type are
   equal exactly when their carrier values are. The reader therefore reads
   `i == j` and `value(i) == value(j)` as one token, in either polarity. *)
Section RestrictedValues.
Context {A : Type} (D : A -> Prop).

Theorem restricted_by_value : (forall a (p q : D a), p = q) ->
    forall x y : {a : A | D a}, x = y <-> proj1_sig x = proj1_sig y.
Proof.
  intros U [a p] [b q]. cbn. split.
  - intro E. now inversion E.
  - intros ->. f_equal. apply U.
Qed.

(* Equal carrier values make two restricted values interchangeable in
   every observation that reads them, including a call or a predicate. *)
Theorem restricted_interchange : forall (B : Type) (f : A -> B) (x y : {a : A | D a}),
    proj1_sig x = proj1_sig y -> f (proj1_sig x) = f (proj1_sig y).
Proof. intros B f x y ->. reflexivity. Qed.

(* A value equation supplies the equation of its endpoints, and conversely;
   a chain may therefore pass through either spelling. *)
Theorem restricted_path : forall (x y z : {a : A | D a}),
    proj1_sig x = proj1_sig y -> proj1_sig y = proj1_sig z -> proj1_sig x = proj1_sig z.
Proof. intros x y z -> ->. reflexivity. Qed.
End RestrictedValues.

Theorem finite_index_by_value : forall n (i j : finite_fiber n),
    i = j <-> proj1_sig i = proj1_sig j.
Proof. intro n. apply restricted_by_value. intros a p q. apply Peano_dec.le_unique. Qed.

Theorem finite_index_congruence : forall n (B : Type) (f : finite_fiber n -> B) (i j : finite_fiber n),
    proj1_sig i = proj1_sig j -> f i = f j.
Proof. intros n B f i j E. now rewrite (proj2 (finite_index_by_value n i j) E). Qed.

Theorem finite_index_transport : forall n (P : finite_fiber n -> Prop) (i j : finite_fiber n),
    proj1_sig i = proj1_sig j -> P i -> P j.
Proof. intros n P i j E. now rewrite (proj2 (finite_index_by_value n i j) E). Qed.

(* SCHEMA-031. A subtype carrier is any ordinary value type or a rigid
   type, itself possibly restricted. Quantifying over the subtype assumes
   its predicate at the carrier value, and the carrier keeps its own domain
   condition: a subtype of a finite index retains the index bound. *)
Theorem restricted_carrier : forall (A : Type) (C : A -> Prop) (D : {a : A | C a} -> Prop)
    (P : {a : A | C a} -> Prop),
    (forall x : {s : {a : A | C a} | D s}, P (proj1_sig x)) <-> (forall s, D s -> P s).
Proof. intros A C D P. apply domain_introduction. Qed.

Theorem restricted_carrier_guard : forall (A : Type) (C : A -> Prop) (D : {a : A | C a} -> Prop)
    (x : {s : {a : A | C a} | D s}),
    C (proj1_sig (proj1_sig x)) /\ D (proj1_sig x).
Proof. intros A C D [[a c] d]. cbn. exact (conj c d). Qed.

Theorem restricted_finite_by_value : forall n (D : finite_fiber n -> Prop),
    (forall i (p q : D i), p = q) ->
    forall x y : {i : finite_fiber n | D i},
      x = y <-> proj1_sig (proj1_sig x) = proj1_sig (proj1_sig y).
Proof.
  intros n D U x y. rewrite (restricted_by_value D U x y).
  apply finite_index_by_value.
Qed.

(* SCHEMA-007. A Boolean parameter has exactly the values true and false,
   so its two cases together are the claim at every value. The reader
   substitutes the decision of True and of False for the parameter. *)
Theorem boolean_cases : forall (P : bool -> Prop), (forall b, P b) <-> P true /\ P false.
Proof.
  intro P. split.
  - intro H. split; apply H.
  - intros [T F] b. destruct b; assumption.
Qed.

Theorem boolean_decisions : forall (P : Prop) (d : {P} + {~ P}),
    ((if d then true else false) = true <-> P) /\ ((if d then true else false) = false <-> ~ P).
Proof.
  intros P [p | n]; repeat split; intros H; try discriminate; try contradiction; auto.
Qed.

Theorem boolean_case_split : forall (P : bool -> Prop),
    P (if (left I : {True} + {~ True}) then true else false) ->
    P (if (right (fun f : False => f) : {False} + {~ False}) then true else false) ->
    forall b, P b.
Proof. intros P T F. apply boolean_cases. split; assumption. Qed.

Section ParametricCollections.
Local Open Scope nat_scope.

(* RFC 0053. A guarded count denotes its positive thresholds even
   when no function deciding its predicate is available. *)
Definition reaches (P : Prop) (n k : nat) := P /\ k <= n.
Definition count_le (P : Prop) (m : nat) (Q : Prop) (n : nat) :=
  forall k, 0 < k -> reaches P m k -> reaches Q n k.

Theorem parametric_count_order : forall P m Q n,
    count_le P m Q n <-> ((P /\ 0 < m) -> Q /\ m <= n).
Proof.
  unfold count_le, reaches. intros P m Q n. split.
  - intros H [p pos]. apply H; auto.
  - intros H k pos [p L]. destruct H as [q R]; [split; auto; lia|].
    split; auto. lia.
Qed.

Theorem parametric_count_zero : forall P m,
    (count_le P m True 0 /\ count_le True 0 P m) <-> ~ (P /\ 0 < m).
Proof.
  intros P m. rewrite !parametric_count_order. intuition lia.
Qed.

Theorem parametric_count_positive : forall P n, reaches P n 1 <-> P /\ 0 < n.
Proof. reflexivity. Qed.

Theorem parametric_count_decision : forall (A : Type) (d : A -> A -> bool),
    (forall x y, d x y = true <-> x = y) ->
    forall x y n k, 0 < k ->
    (reaches (x = y) n k <-> k <= if d x y then n else 0).
Proof.
  intros A d D x y n k pos. unfold reaches. rewrite <- (D x y).
  destruct (d x y); intuition (discriminate || lia).
Qed.

Theorem parametric_decision_checked : forall atom C (M : model C) p e (P : Prop) (b : bool),
    uniform p e = true -> bounded_kernel_check C p e = true ->
    (body atom p -> (b = true <-> P)) ->
    (P \/ ~ P) /\ (~ P \/ P).
Proof.
  intros atom C M p e P b U E R.
  destruct (R (proj2 (typed_replay_sound atom C M p e U E))) as [F G].
  destruct b.
  - assert (H : P) by (apply F; reflexivity). auto.
  - assert (H : ~ P) by (intro H; apply G in H; discriminate). auto.
Qed.

(* SCHEMA-028,085. A reflected test may also guard the remaining
   proposition of a disjunction. Keep Q under the negative guard. *)
Theorem parametric_decision_guarded : forall atom C (M : model C) p e (P Q : Prop) (b : bool),
    uniform p e = true -> bounded_kernel_check C p e = true ->
    (body atom p -> (b = true <-> P) /\ (~ P -> Q)) ->
    (P \/ (~ P /\ Q)) /\ ((~ P /\ Q) \/ P).
Proof.
  intros atom C M p e P Q b U E R.
  destruct (parametric_decision_checked atom C M p e P b U E
    (fun h => proj1 (R h))) as [[H|H] _].
  - split; auto.
  - pose proof (proj2 (R (proj2 (typed_replay_sound atom C M p e U E))) H).
    split; auto.
Qed.

Theorem parametric_decision_arms : forall atom C (M : model C) p e
    (A : Type) (G : Prop) (d : {G} + {~G}) (yes : G -> A) (no : ~G -> A) (z : A),
    uniform p e = true -> bounded_kernel_check C p e = true ->
    (body atom p -> (forall h, yes h = z) /\ (forall h, no h = z)) ->
    (match d with left h => yes h | right h => no h end) = z.
Proof.
  intros atom C M p e A G d yes no z U E R.
  destruct (R (proj2 (typed_replay_sound atom C M p e U E))) as [Y N].
  destruct d; auto.
Qed.

Theorem parametric_decision_reflected : forall atom C (M : model C) p e
    (A : Type) (P : Prop) (b : bool) (yes no z : A),
    uniform p e = true -> bounded_kernel_check C p e = true ->
    (body atom p -> (b = true <-> P) /\ (P -> yes = z) /\ (~P -> no = z)) ->
    (if b then yes else no) = z.
Proof.
  intros atom C M p e A P b yes no z U E R.
  destruct (R (proj2 (typed_replay_sound atom C M p e U E))) as [[F G] [Y N]].
  destruct b.
  - apply Y, F. reflexivity.
  - apply N. intro H. apply G in H. discriminate.
Qed.

Theorem parametric_key_decision : forall (A : Type) (d : A -> A -> bool),
    (forall x y, d x y = true <-> x = y) ->
    forall x y : A, {x = y} + {x <> y}.
Proof.
  intros A d D x y. destruct (d x y) eqn:E.
  - left. now apply (proj1 (D x y)).
  - right. intro H. apply (proj2 (D x y)) in H. congruence.
Qed.

(* SCHEMA-028,067. Both the earlier proof and the caller's discharge
   are checked. Neither the type of d nor a decision at another instance
   supplies the reflection premise for this use. *)
Theorem parametric_reflection_replay : forall C (M : model C) source use p e q f
    (G D : Type) (A : G -> Type) (d : forall g, A g -> A g -> bool)
    (H P : G -> Prop) (s : D -> G) x,
    uniform p e = true -> bounded_kernel_check C p e = true ->
    uniform q f = true -> bounded_kernel_check C q f = true ->
    (body source p -> forall g,
        (forall a b, d g a b = true <-> a = b) -> H g -> P g) ->
    (body use q -> (forall a b, d (s x) a b = true <-> a = b) /\ H (s x)) ->
    P (s x).
Proof.
  intros C M source use p e q f G D A d H P s x U E V F original caller.
  destruct (caller (proj2 (typed_replay_sound use C M q f V F))) as [decision other].
  exact (original (proj2 (typed_replay_sound source C M p e U E)) (s x) decision other).
Qed.

Theorem parametric_same_arms : forall (A : Type) (d : bool) (x : A),
    (if d then x else x) = x.
Proof. intros A [] x; reflexivity. Qed.

Definition image_member {A B : Type} (xs : list A) (f : A -> B) (y : B) :=
  exists i x, nth_error xs i = Some x /\ f x = y.

Theorem parametric_image_bound : forall (A B : Type) (xs : list A) (f : A -> B) y,
    image_member xs f y <->
    exists i, i < length xs /\
       forall x, nth_error xs i = Some x -> f x = y.
Proof.
  intros A B xs f y. split.
  - intros [i [x [H E]]]. exists i. split.
    + apply nth_error_Some. now rewrite H.
    + intros a R. congruence.
  - intros [i [L F]]. destruct (sequence_witness A xs i L) as [x H].
    exists i, x. auto.
Qed.

Theorem parametric_image_exists : forall (A B : Type) (xs : list A) (f : A -> B),
    (exists y, image_member xs f y) <-> 0 < length xs.
Proof.
  intros A B xs f. split.
  - intros [y H]. apply parametric_image_bound in H. destruct H as [i [L _]]. lia.
  - intro L. destruct (sequence_witness A xs 0 L) as [x H].
    exists (f x), 0, x. auto.
Qed.

Theorem parametric_image_empty : forall (A B : Type) (xs : list A) (f : A -> B),
    (forall y, ~ image_member xs f y) <-> length xs = 0.
Proof.
  intros A B xs f. pose proof (parametric_image_exists A B xs f) as E.
  split.
  - intro H. assert (~ (exists y, image_member xs f y)) by (intros [y M]; exact (H y M)).
    assert (~ (0 < length xs)) by tauto. lia.
  - intros L y H. assert (0 < length xs) by (apply E; now exists y). lia.
Qed.

Theorem parametric_image_forall : forall (A B : Type) (xs : list A) (f : A -> B) (P : B -> Prop),
    (forall y, image_member xs f y -> P y) <->
    (forall x, image_member xs (fun a => a) x -> P (f x)).
Proof.
  intros A B xs f P. split.
  - intros H x [i [a [R E]]]. subst x. apply H. exists i, a. auto.
  - intros H y [i [a [R E]]]. subst y. apply H. exists i, a. auto.
Qed.

Theorem parametric_image_exclusion : forall (A : Type) (P : A -> Prop) x,
    ((forall y, P y -> x <> y) <-> ~ P x) /\
    ((forall y, P y -> y <> x) <-> ~ P x).
Proof. intros A P x. split; split; firstorder congruence. Qed.

Theorem parametric_transport_equality : forall (A : Type) i j (x y : sized A i) (h g : i = j),
    proj1_sig (transport_size x h) = proj1_sig (transport_size y g) <->
    proj1_sig x = proj1_sig y.
Proof. reflexivity. Qed.

End ParametricCollections.

(* RFC 0051. A later domain is indexed by the value actually supplied
   at every preceding slot. A slot can itself be a sort or a dictionary. *)
Inductive ordered_signature : Type :=
| ordered_end
| ordered_bind (A : Type) (tail : A -> ordered_signature).

Fixpoint ordered_values (s : ordered_signature) : Type :=
  match s with
  | ordered_end => unit
  | ordered_bind A next => {x : A & ordered_values (next x)}
  end.

Inductive ordered_args (G : Type) : ordered_signature -> Type :=
| ordered_nil : ordered_args G ordered_end
| ordered_cons (A : Type) (next : A -> ordered_signature)
    (value : G -> A) (rest : forall g, ordered_values (next (value g))) :
    ordered_args G (ordered_bind A next).

Definition ordered_apply {G s} (args : ordered_args G s) (g : G) : ordered_values s :=
  match args in ordered_args _ t return ordered_values t with
  | ordered_nil _ => tt
  | ordered_cons _ A next value rest =>
      existT (fun a => ordered_values (next a)) (value g) (rest g)
  end.

Definition ordered_weaken {G H s} (args : ordered_args G s) (f : H -> G) : ordered_args H s :=
  match args in ordered_args _ t return ordered_args H t with
  | ordered_nil _ => ordered_nil H
  | ordered_cons _ A next value rest =>
      ordered_cons H A next (fun h => value (f h)) (fun h => rest (f h))
  end.

Theorem ordered_weakening : forall G H s (args : ordered_args G s) (f : H -> G) h,
    ordered_apply (ordered_weaken args f) h = ordered_apply args (f h).
Proof. intros G H s args. destruct args; reflexivity. Qed.

Theorem ordered_composition : forall G H K s (args : ordered_args G s)
    (f : H -> G) (g : K -> H) k,
    ordered_apply (ordered_weaken (ordered_weaken args f) g) k =
    ordered_apply args (f (g k)).
Proof. intros. now rewrite !ordered_weakening. Qed.

Theorem ordered_substitution : forall s (P : ordered_values s -> Prop),
    (forall x, P x) -> forall G (a : ordered_args G s) g, P (ordered_apply a g).
Proof. intros s P H G a g. apply H. Qed.

Fixpoint ordered_all (s : ordered_signature) : (ordered_values s -> Prop) -> Prop :=
  match s as t return (ordered_values t -> Prop) -> Prop with
  | ordered_end => fun P => P tt
  | ordered_bind A next => fun P => forall a : A,
      ordered_all (next a) (fun rest => P (existT _ a rest))
  end.

Theorem ordered_formation : forall s (P : ordered_values s -> Prop),
    ordered_all s P <-> forall x, P x.
Proof.
  induction s as [|A next IH]; intro P; simpl.
  - split; [intros H []|intro H]; auto.
  - split.
    + intros H [a xs]. exact (proj1 (IH a _) (H a) xs).
    + intros H a. apply (proj2 (IH a _)). intro xs. apply H.
Qed.

Theorem ordered_projection : forall G A next v rest g,
    projT2 (ordered_apply (ordered_cons G A next v rest) g) = rest g.
Proof. reflexivity. Qed.

Theorem ordered_family_level : forall G H s (args : ordered_args G s)
    (level : ordered_values s -> nat) (f : H -> G) h,
    level (ordered_apply (ordered_weaken args f) h) = level (ordered_apply args (f h)).
Proof. intros. now rewrite ordered_weakening. Qed.

Theorem ordered_field : forall G s (args : ordered_args G s)
    (D : ordered_values s -> Type) (field : forall x, D x -> Type)
    (projection : forall x d, field x d)
    (d : forall g, D (ordered_apply args g))
    (P : forall x d, field x d -> Prop),
    (forall x v, P x v (projection x v)) ->
    forall g, P (ordered_apply args g) (d g) (projection _ (d g)).
Proof. intros. apply H. Qed.

(* RFC 0051. Sorting uses syntax only. A permutation proof suffices
   even when equality in the carrier is not decidable. *)
Section ProductReplay.
Local Open Scope nat_scope.
Context {A : Type} (op : A -> A -> A) (unit : A).
Hypotheses (assoc : forall x y z, op (op x y) z = op x (op y z))
           (comm : forall x y, op x y = op y x)
           (left_id : forall x, op unit x = x)
           (right_id : forall x, op x unit = x).
Definition product (xs : list A) := fold_right op unit xs.

Theorem product_append : forall xs ys, product (xs ++ ys) = op (product xs) (product ys).
Proof.
  induction xs as [|a xs IH]; intro ys; cbn [product fold_right app].
  - symmetry. apply left_id.
  - change (op a (product (xs ++ ys)) = op (op a (product xs)) (product ys)).
    rewrite IH. symmetry. apply assoc.
Qed.

Theorem product_permutation : forall xs ys,
    Permutation xs ys -> product xs = product ys.
Proof.
  intros xs ys H. induction H.
  - reflexivity.
  - unfold product in *. simpl. now rewrite IHPermutation.
  - unfold product. simpl. rewrite <- !assoc. now rewrite (comm y x).
  - now transitivity (product l').
Qed.

Theorem product_insert : forall x y p q,
    product p = unit -> product q = unit ->
    Permutation (x ++ p) (y ++ q) -> product x = product y.
Proof.
  intros x y p q P Q E. apply product_permutation in E.
  now rewrite !product_append, P, Q, !right_id in E.
Qed.

Variable iter : nat -> A -> A.
Hypotheses (zero : forall a, iter 0 a = unit)
           (step : forall n a, iter (S n) a = op (iter n a) a).

Definition repeated n xs := product (map (iter n) xs).

Theorem product_zero : forall xs, repeated 0 xs = unit.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  change (op (iter 0 x) (repeated 0 xs) = unit). now rewrite zero, IH, left_id.
Qed.

Theorem product_successor : forall n xs, repeated (S n) xs = op (repeated n xs) (product xs).
Proof.
  intros n xs. induction xs as [|x xs IH].
  - change (unit = op unit unit). now rewrite left_id.
  - change (op (iter (S n) x) (repeated (S n) xs) =
            op (op (iter n x) (repeated n xs)) (op x (product xs))).
    rewrite step, IH, !assoc. rewrite <- (assoc x), (comm x (repeated n xs)). now rewrite assoc.
Qed.

Theorem product_iteration : forall xs ys, product xs = product ys ->
    forall n, repeated n xs = repeated n ys.
Proof.
  intros xs ys H n. induction n as [|n IH].
  - now rewrite !product_zero.
  - now rewrite !product_successor, IH, H.
Qed.
Theorem product_concat : forall xss,
    product (map product xss) = product (concat xss).
Proof.
  induction xss as [|xs rest IH]; [reflexivity|].
  change (op (product xs) (product (map product rest)) = product (xs ++ concat rest)).
  now rewrite IH, product_append.
Qed.
End ProductReplay.

(* The correspondence premise recovers only the six field equations,
   not the desired equality, its base case or its induction step. *)
Theorem product_checked_iteration : forall atom C (M : model C) p e
    (A : Type) (op : A -> A -> A) u (it : nat -> A -> A) (xs ys : list (list A)),
    uniform p e = true -> bounded_kernel_check C p e = true ->
    (body atom p ->
      (forall a b c, op (op a b) c = op a (op b c)) /\
      (forall a b, op a b = op b a) /\
      (forall a, op u a = a) /\ (forall a, op a u = a) /\
      (forall a, it O a = u) /\ (forall n a, it (S n) a = op (it n a) a)) ->
    Permutation (concat xs) (concat ys) ->
    forall n, repeated op u it n (map (product op u) xs) =
              repeated op u it n (map (product op u) ys).
Proof.
  intros atom C M p e A op u it xs ys U E R permutation.
  destruct (R (proj2 (typed_replay_sound atom C M p e U E)))
    as [assoc [comm [leftid [rightid [base step]]]]].
  apply (product_iteration op u assoc comm leftid it base step).
  rewrite !(product_concat op u assoc leftid).
  now apply product_permutation.
Qed.

Theorem product_checked_balance : forall atom C (M : model C) p e
    (A : Type) (op : A -> A -> A) u (xs ys l r : list A),
    uniform p e = true -> bounded_kernel_check C p e = true ->
    (body atom p ->
      (forall a b c, op (op a b) c = op a (op b c)) /\
      (forall a b, op a b = op b a) /\
      (forall a, op u a = a) /\ (forall a, op a u = a) /\
      product op u l = u /\ product op u r = u) ->
    Permutation (xs ++ l) (ys ++ r) -> product op u xs = product op u ys.
Proof.
  intros atom C M p e A op u xs ys l r U E R permutation.
  destruct (R (proj2 (typed_replay_sound atom C M p e U E)))
    as [assoc [comm [leftid [rightid [L R']]]]].
  exact (product_insert op u assoc comm leftid rightid xs ys l r L R' permutation).
Qed.

Theorem product_replay_checked : forall atom C (M : model C) p e (P : nat -> Prop),
    uniform p e = true -> bounded_kernel_check C p e = true ->
    (body atom p -> P O /\ (forall n, P n -> P (S n))) ->
    forall n, P n.
Proof.
  intros atom C M p e P U E R.
  destruct (R (proj2 (typed_replay_sound atom C M p e U E))) as [Z S].
  exact (nat_ind P Z S).
Qed.

Section QuotientReplay.
  Context {A B : Type} (R : A -> A -> Prop) (F : A -> B).
  Definition same_class (x y : A) := forall z, R z x <-> R z y.

  Theorem quotient_equality :
    (forall x, R x x) ->
    (forall x y, R x y -> R y x) ->
    (forall x y z, R x y /\ R y z -> R x z) ->
    forall x y, R x y <-> same_class x y.
  Proof.
    intros refl sym trans x y. split.
    - intros H z. split.
      + intro Z. apply (trans z x y). auto.
      + intro Z. apply (trans z y x). auto.
    - intro C. exact (proj1 (C x) (refl x)).
  Qed.

  Theorem quotient_lift :
    (forall x, R x x) ->
    (forall x y, R x y -> R y x) ->
    (forall x y z, R x y /\ R y z -> R x z) ->
    (forall x y, R x y -> F x = F y) ->
    forall x y, same_class x y -> F x = F y.
  Proof.
    intros H S T I x y E.
    exact (I x y (proj2 (quotient_equality H S T x y) E)).
  Qed.

  Theorem quotient_substitution : forall (G : Type) (x y : G -> A),
    (forall a b, R a b -> F a = F b) ->
    forall g, R (x g) (y g) -> F (x g) = F (y g).
  Proof. intros G x y H g. apply H. Qed.
End QuotientReplay.

(* SCHEMA-027, SCHEMA-028, SCHEMA-037 and SCHEMA-038. *)
Section ExactModels.
  Local Open Scope Z_scope.
  Definition truncating_pair (a b : Z) :=
    if b =? 0 then (0,a) else (Z.quot a b, Z.rem a b).
  Definition corrected_pair (a b : Z) :=
    let '(q,r) := truncating_pair a b in
    if b =? 0 then (q,r) else
    if r <? 0 then
      (q - (if 0 <? b then 1 else -1), r + (if 0 <? b then b else -b))
    else (q,r).

  Theorem models_at_zero : forall a,
      truncating_pair a 0 = (0,a) /\ corrected_pair a 0 = (0,a).
  Proof. split; reflexivity. Qed.

  Theorem observed_model : forall (G B : Type) (model : Z -> Z -> B)
      (terms : list (G -> Z)) (x y : G -> Z) i j g,
      nth_error terms i = Some x -> nth_error terms j = Some y ->
      match nth_error (observations terms g) i, nth_error (observations terms g) j with
      | Some a, Some b => model a b = model (x g) (y g)
      | _, _ => False
      end.
  Proof.
    intros G B model terms x y i j g X Y.
    rewrite (observation_slot terms i x g X), (observation_slot terms j y g Y).
    reflexivity.
  Qed.

  Theorem corrected_pair_exact : forall a b, b <> 0 ->
      let '(q,r) := corrected_pair a b in a = b * q + r /\ 0 <= r < Z.abs b.
  Proof.
    intros a b H.
    pose proof (Z.quot_rem a b H) as E.
    pose proof (Z.rem_bound_abs a b H) as B.
    unfold corrected_pair, truncating_pair.
    rewrite (proj2 (Z.eqb_neq b 0) H).
    destruct (Z.ltb_spec (Z.rem a b) 0);
      destruct (Z.ltb_spec 0 b); split; try nia; lia.
  Qed.

  Theorem natural_cut : forall a b : Z, 0 <= a -> 0 <= b ->
      (if a <? b then 0 else a - b) = Z.max 0 (a - b).
  Proof. intros. destruct (Z.ltb_spec a b); lia. Qed.

  Theorem decide_holds : forall (P : Prop) (b : bool),
      (b = true <-> P) -> (if b then True else False) <-> P.
  Proof. intros P [] H; simpl in *; intuition discriminate. Qed.
End ExactModels.

(* SCHEMA-037,038,067. Congruence modulo zero is equality. *)
Section ResidueReplay.
Local Open Scope Z_scope.
Definition erem a d := snd (corrected_pair a d).
Definition congruent d x y := exists k : Z, x = y + d * k.

Theorem residue_reduce : forall a d, congruent d (erem a d) a.
Proof.
  intros a d. destruct (Z.eq_dec d 0) as [->|H].
  - exists 0. change (a = a + 0). lia.
  - pose proof (corrected_pair_exact a d H) as E. unfold erem.
    destruct (corrected_pair a d) as [q r]. simpl.
    exists (-q). nia.
Qed.

Theorem residue_unique : forall a b d, congruent d a b -> erem a d = erem b d.
Proof.
  intros a b d [k E]. destruct (Z.eq_dec d 0) as [->|H].
  - assert (a = b) by lia. now subst.
  - pose proof (corrected_pair_exact a d H) as A.
    pose proof (corrected_pair_exact b d H) as B. unfold erem.
    destruct (corrected_pair a d) as [x r], (corrected_pair b d) as [y s].
    simpl. assert (L : r - s = d * (k + y - x)) by nia.
    destruct (Z.eq_dec (k + y - x) 0) as [Z|N].
    + rewrite Z in L. lia.
    + assert (1 <= Z.abs (k + y - x)) by lia.
      assert (D : Z.abs (r - s) < Z.abs d) by lia.
      rewrite L, Z.abs_mul in D. nia.
Qed.

(* [l = r] is the one ordinary scalar subgoal. Every change of
   representative, including both arms of a choice, has a derivation. *)
Inductive residue_steps (d l r : Z) : Z -> Z -> Prop :=
| rs_checked : residue_steps d l r l r
| rs_refl : forall x, residue_steps d l r x x
| rs_divisor : residue_steps d l r d 0
| rs_mod : forall x, residue_steps d l r (erem x d) x
| rs_sym : forall x y, residue_steps d l r x y -> residue_steps d l r y x
| rs_trans : forall x y z, residue_steps d l r x y -> residue_steps d l r y z ->
    residue_steps d l r x z
| rs_add : forall x y a b, residue_steps d l r x y -> residue_steps d l r a b ->
    residue_steps d l r (x+a) (y+b)
| rs_sub : forall x y a b, residue_steps d l r x y -> residue_steps d l r a b ->
    residue_steps d l r (x-a) (y-b)
| rs_mul : forall x y a b, residue_steps d l r x y -> residue_steps d l r a b ->
    residue_steps d l r (x*a) (y*b)
| rs_choice : forall (c : bool) x y z, residue_steps d l r x z -> residue_steps d l r y z ->
    residue_steps d l r (if c then x else y) z.

Theorem residue_sound : forall d l r a b,
    l = r -> residue_steps d l r a b -> congruent d a b.
Proof.
  intros d l r a b E S. induction S; unfold congruent in *.
  - exists 0. lia.
  - exists 0. lia.
  - exists 1. lia.
  - apply residue_reduce.
  - destruct IHS as [k K]. exists (-k). nia.
  - destruct IHS1 as [k K], IHS2 as [j J]. exists (k+j). nia.
  - destruct IHS1 as [k K], IHS2 as [j J]. exists (k+j). nia.
  - destruct IHS1 as [k K], IHS2 as [j J]. exists (k-j). nia.
  - destruct IHS1 as [k K], IHS2 as [j J]. exists (k*a+y*j).
    rewrite K. rewrite J. ring.
  - now destruct c.
Qed.

Theorem residue_replay_checked : forall C (M : model C) p e rho x y l r d a b
    (T : Type) (context : Z -> T),
    bounded_kernel_check C p e = true ->
    finite_prefix (m_carrier C M) (m_interp C M) [] p rho (PEq (TInt 0 true) x y) ->
    eval (m_carrier C M) (m_interp C M) rho x = VZ l ->
    eval (m_carrier C M) (m_interp C M) rho y = VZ r ->
    residue_steps d l r a b ->
    context (erem a d) = context (erem b d).
Proof.
  intros C M p e rho x y l r d a b T f E F X Y S.
  pose proof (finite_replay_prefix _ _ _ _ _ _ F (bounded_kernel_sound C M p e E)) as H.
  cbn [holds] in H. rewrite X, Y in H. injection H as Eq.
  f_equal. apply residue_unique. exact (residue_sound d l r a b Eq S).
Qed.
End ResidueReplay.

(* A local witness is an argument to one arm. It cannot be returned
   as a proof of the guard independently of the selected path. *)
Definition scoped_choice {T : Type} {P : Prop} (d : {P} + {~ P})
    (yes : P -> T) (no : ~ P -> T) : T :=
  match d with left h => yes h | right h => no h end.

Theorem scoped_choice_defined : forall (T : Type) (P : Prop)
    (d : {P} + {~ P}) (yes : P -> T) (no : ~ P -> T) (Q : T -> Prop),
    (forall h, Q (yes h)) -> (forall h, Q (no h)) ->
    Q (scoped_choice d yes no).
Proof. intros T P [h|h] y n Q Y N; [apply Y|apply N]. Qed.

Theorem scoped_choice_substitution : forall (G D T : Type) (P : G -> Prop)
    (d : forall g, {P g} + {~ P g}) (yes : forall g, P g -> T)
    (no : forall g, ~ P g -> T) (s : D -> G) i,
    scoped_choice (d (s i)) (yes (s i)) (no (s i)) =
    (fun j => scoped_choice (d (s j)) (fun h => yes (s j) h) (fun h => no (s j) h)) i.
Proof. reflexivity. Qed.

(* SCHEMA-004,067. The private replay transport carries the source tree.
   The checker infers a candidate assignment from corresponding positions
   and then checks it at every leaf. No token numbering order is assumed. *)
From Stdlib Require Import String.
Local Open Scope nat_scope.
Definition pure_token := TValue "cppl:typed-law-atom"%string [].
Inductive logical : Type :=
| LSlot : nat -> logical
| LBottom : logical
| LTop : logical
| LArrow : logical -> logical -> logical
| LBoth : logical -> logical -> logical
| LEither : logical -> logical -> logical
| LIff : logical -> logical -> logical.

Fixpoint meaning (v : nat -> Prop) (s : logical) : Prop :=
  match s with
  | LSlot i => v i
  | LBottom => False
  | LTop => True
  | LArrow a b => meaning v a -> meaning v b
  | LBoth a b => meaning v a /\ meaning v b
  | LEither a b => meaning v a \/ meaning v b
  | LIff a b => meaning v a <-> meaning v b
  end.

Fixpoint pure_pairs (s : logical) (p : prop) : list (nat * nat) :=
  match s, p with
  | LSlot i, PEq _ (Var k) _ => [(k,i)]
  | LArrow a b, PImp x y | LBoth a b, PAnd x y | LEither a b, POr x y
  | LIff a b, PAnd (PImp x y) _ => pure_pairs a x ++ pure_pairs b y
  | _, _ => []
  end.

Definition pure_index (pairs : list (nat * nat)) k :=
  match find (fun t => Nat.eqb (fst t) k) pairs with
  | Some t => snd t
  | None => 64
  end.
Definition pure_atom pairs (v : nat -> Prop) (p : prop) : Prop :=
  match p with PEq _ (Var k) _ => v (pure_index pairs k) | _ => False end.

Fixpoint pure_align slots width pairs (s : logical) (p : prop) : bool :=
  match s, p with
  | LSlot i, PEq t (Var k) (Var 0) =>
      ty_eqb t pure_token && Nat.ltb i slots && Nat.ltb 0 k && Nat.leb k width &&
      Nat.eqb (pure_index pairs k) i &&
      Nat.eqb (pure_index (map (fun t => (snd t, fst t)) pairs) i) k
  | LBottom, PFalse | LTop, PImp PFalse PFalse => true
  | LArrow a b, PImp x y | LBoth a b, PAnd x y | LEither a b, POr x y =>
      pure_align slots width pairs a x && pure_align slots width pairs b y
  | LIff a b, PAnd (PImp x y) r =>
      pure_align slots width pairs a x && pure_align slots width pairs b y && prop_eqb r (PImp y x)
  | _, _ => false
  end.

Theorem pure_align_sound : forall slots width pairs s p v,
    pure_align slots width pairs s p = true ->
    (interpret (pure_atom pairs v) p <-> meaning v s).
Proof.
  intros slots width pairs s. induction s; intros p v H; destruct p;
    cbn [pure_align] in H; try discriminate.
  - destruct t0; try discriminate. destruct t1; try discriminate.
    destruct n1; try discriminate. repeat rewrite andb_true_iff in H.
    destruct H as [[_ E] _]. apply Nat.eqb_eq in E. cbn [interpret pure_atom meaning]. now rewrite E.
  - reflexivity.
  - destruct p1; try discriminate. destruct p2; try discriminate. simpl. tauto.
  - apply andb_true_iff in H as [X Y]. cbn [interpret meaning].
    rewrite (IHs1 _ v X), (IHs2 _ v Y). reflexivity.
  - apply andb_true_iff in H as [X Y]. cbn [interpret meaning].
    rewrite (IHs1 _ v X), (IHs2 _ v Y). reflexivity.
  - apply andb_true_iff in H as [X Y]. cbn [interpret meaning].
    rewrite (IHs1 _ v X), (IHs2 _ v Y). reflexivity.
  - destruct p1; try discriminate. repeat rewrite andb_true_iff in H.
    destruct H as [[X Y] E]. apply prop_eqb_eq in E. subst p2. cbn [interpret meaning].
    rewrite (IHs1 _ v X), (IHs2 _ v Y). tauto.
Qed.

Fixpoint pure_prefix (p : prop) (count : nat) : bool :=
  match p, count with
  | PAll t q, S n => ty_eqb t pure_token && pure_prefix q n
  | PAll _ _, 0 => false
  | _, 0 => true
  | _, _ => false
  end.
Definition pure_check slots s p :=
  let q := branch_body p in
  let pairs := pure_pairs s q in
  let width := List.length (nodup Nat.eq_dec (map fst pairs)) in
  Nat.leb slots 64 && Nat.leb width slots &&
  pure_prefix p (if Nat.eqb width 0 then 0 else S width) &&
  pure_align slots width pairs s q.

Theorem pure_check_sound : forall slots s p,
    pure_check slots s p = true -> (forall atom, body atom p) -> forall v, meaning v s.
Proof.
  intros slots s p H V v. unfold pure_check in H. apply andb_true_iff in H as [_ A].
  apply (proj1 (pure_align_sound _ _ _ _ _ v A)). apply branch_body_exact, V.
Qed.

(* A propositional reference proves the specialized prerequisites, not
   the original conclusion a second time. Rebuild the latter separately. *)
Definition logical_eq_dec : forall x y : logical, {x = y} + {x <> y}.
Proof. decide equality. apply Nat.eq_dec. Defined.

Fixpoint pure_scoped slots s :=
  match s with
  | LSlot i => Nat.ltb i slots
  | LTop | LBottom => true
  | LArrow a b | LBoth a b | LEither a b | LIff a b =>
      pure_scoped slots a && pure_scoped slots b
  end.

Fixpoint pure_subst (args : list logical) s :=
  match s with
  | LSlot i => nth i args LBottom
  | LTop => LTop
  | LBottom => LBottom
  | LArrow a b => LArrow (pure_subst args a) (pure_subst args b)
  | LBoth a b => LBoth (pure_subst args a) (pure_subst args b)
  | LEither a b => LEither (pure_subst args a) (pure_subst args b)
  | LIff a b => LIff (pure_subst args a) (pure_subst args b)
  end.

Theorem pure_subst_sound : forall args v s,
    meaning v (pure_subst args s) <->
    meaning (fun i => meaning v (nth i args LBottom)) s.
Proof.
  intros args v s. induction s; cbn [meaning pure_subst]; try reflexivity;
    rewrite IHs1, IHs2; reflexivity.
Qed.

Definition pure_statement hs q := fold_right LArrow q hs.
Definition pure_required args hs := fold_left LBoth (map (pure_subst args) hs) LTop.

Theorem pure_statement_sound : forall hs q v,
    meaning v (pure_statement hs q) <-> (Forall (meaning v) hs -> meaning v q).
Proof.
  intros hs q v. induction hs as [|h hs IH].
  - simpl. split; [auto|intro H; apply H; constructor].
  - change ((meaning v h -> meaning v (pure_statement hs q)) <->
      (Forall (meaning v) (h :: hs) -> meaning v q)).
    rewrite IH. split.
    + intros H F. inversion F. auto.
    + intros H a b. apply H. now constructor.
Qed.

Theorem pure_required_sound : forall args v hs,
    meaning v (pure_required args hs) ->
    Forall (meaning (fun i => meaning v (nth i args LBottom))) hs.
Proof.
  intros args v hs. unfold pure_required. generalize LTop.
  induction hs as [|h hs IH]; intros acc H; [constructor|].
  assert (keep : forall xs a, meaning v (fold_left LBoth xs a) -> meaning v a).
  { induction xs as [|x xs K]; intros a E; [exact E|exact (proj1 (K (LBoth a x) E))]. }
  constructor.
  - apply (proj1 (pure_subst_sound args v h)).
    exact (proj2 (keep (map (pure_subst args) hs) (LBoth acc (pure_subst args h)) H)).
  - exact (IH (LBoth acc (pure_subst args h)) H).
Qed.

Definition pure_apply arity hs q args slots given result goal :=
  Nat.eqb arity (List.length args) && forallb (pure_scoped arity) (q :: hs) &&
  forallb (pure_scoped slots) args &&
  (if logical_eq_dec (pure_subst args q) result then
     pure_check slots (pure_statement given (pure_required args hs)) goal
   else false).

Theorem pure_apply_sound : forall arity hs q args slots given result goal,
    pure_apply arity hs q args slots given result goal = true ->
    (forall v, meaning v (pure_statement hs q)) ->
    (forall atom, body atom goal) ->
    forall v, meaning v (pure_statement given result).
Proof.
  intros arity hs q args slots given result goal A earlier checked v.
  unfold pure_apply in A. apply andb_true_iff in A as [_ A].
  destruct (logical_eq_dec _ _) as [E|]; [subst result|discriminate].
  apply pure_statement_sound. intro facts. apply pure_subst_sound.
  apply (proj1 (pure_statement_sound hs q _) (earlier _)).
  apply pure_required_sound.
  apply (proj1 (pure_statement_sound given _ v) (pure_check_sound _ _ _ A checked v)).
  exact facts.
Qed.

(* SCHEMA-070 to SCHEMA-073. A written proof over propositions. An
   introduction moves an antecedent behind the premises. A lemma is an
   earlier claim over exactly the premises in force. The goal that the
   steps leave is one of the premises. *)
Inductive pure_step :=
| PureIntro : pure_step
| PureLemma : list logical -> logical -> pure_step.

Fixpoint pure_cut (hs : list logical) (q : logical) (steps : list pure_step) : bool :=
  match steps with
  | [] => if in_dec logical_eq_dec q hs then true else false
  | PureIntro :: rest =>
      match q with
      | LArrow a b => pure_cut (hs ++ [a]) b rest
      | _ => false
      end
  | PureLemma given result :: rest =>
      (if list_eq_dec logical_eq_dec given hs then true else false) &&
      pure_cut (hs ++ [result]) q rest
  end.

Fixpoint pure_lemmas (steps : list pure_step) : Prop :=
  match steps with
  | [] => True
  | PureIntro :: rest => pure_lemmas rest
  | PureLemma given result :: rest =>
      (forall v, meaning v (pure_statement given result)) /\ pure_lemmas rest
  end.

Theorem pure_cut_sound : forall steps hs q,
    pure_cut hs q steps = true -> pure_lemmas steps ->
    forall v, meaning v (pure_statement hs q).
Proof.
  induction steps as [|step rest IH]; intros hs q H L v;
    apply pure_statement_sound; intro F.
  - cbn [pure_cut] in H. destruct (in_dec logical_eq_dec q hs) as [I|]; [|discriminate].
    exact (proj1 (Forall_forall _ _) F q I).
  - destruct step as [|given result]; cbn [pure_cut pure_lemmas] in H, L.
    + destruct q; try discriminate. cbn [meaning]. intro A.
      apply (proj1 (pure_statement_sound _ _ v) (IH _ _ H L v)).
      apply Forall_app. split; [exact F|]. constructor; [exact A|constructor].
    + apply andb_true_iff in H as [E H].
      destruct (list_eq_dec logical_eq_dec given hs) as [->|]; [|discriminate].
      destruct L as [earlier L].
      apply (proj1 (pure_statement_sound _ _ v) (IH _ _ H L v)).
      apply Forall_app. split; [exact F|]. constructor; [|constructor].
      exact (proj1 (pure_statement_sound hs result v) (earlier v) F).
Qed.

(* SCHEMA-029,067. One variable equality and two flat applications.
   No operation on the represented values is used to align the slots. *)
Inductive rigid_entry :=
| RSort : nat -> rigid_entry
| RigidValue : nat -> rigid_entry
| ROperation : list nat -> nat -> rigid_entry.

Record rigid_law := RigidLaw {
  rx : nat; ry : nat;
  rf : nat; rxs : list nat;
  rg : nat; rys : list nat
}.

Definition rigid_sort (ctx : list rigid_entry) i :=
  match nth_error ctx i with Some (RSort _) => true | _ => false end.
Definition rigid_value (ctx : list rigid_entry) i a :=
  match nth_error ctx i with Some (RigidValue j) => Nat.eqb j a | _ => false end.

Fixpoint rigid_scope (prefix ctx : list rigid_entry) : bool :=
  match ctx with
  | [] => true
  | t :: ts =>
    (match t with
     | RSort u => Nat.leb u 255
     | RigidValue i => rigid_sort prefix i
     | ROperation args res =>
       Nat.ltb 0 (List.length args) && Nat.ltb (List.length args) 64 &&
       forallb (rigid_sort prefix) (res :: args)
     end) && rigid_scope (prefix ++ [t]) ts
  end.

Fixpoint rigid_inputs ctx xs args :=
  match xs, args with
  | [], [] => true
  | i :: rest, a :: tail => rigid_value ctx i a && rigid_inputs ctx rest tail
  | _, _ => false
  end.

Definition rigid_typed ctx r :=
  Nat.leb (List.length ctx) 64 && rigid_scope [] ctx && Nat.eqb (rf r) (rg r) &&
  match nth_error ctx (rx r), nth_error ctx (rf r) with
  | Some (RigidValue a), Some (ROperation args _) =>
      rigid_value ctx (ry r) a &&
      rigid_inputs ctx (rxs r) args && rigid_inputs ctx (rys r) args
  | _, _ => false
  end.

Definition rigid_hyp x y := if Nat.eqb x y then LTop else LSlot 0.
Definition rigid_coord x y i j :=
  if Nat.eqb i j then Some LTop
  else if (Nat.eqb i x && Nat.eqb j y) || (Nat.eqb i y && Nat.eqb j x)
       then Some (LSlot 0) else None.

(* Keep the first coordinate, including a reflexive one. Only later
   reflexive coordinates disappear from the left-associated goal. *)
Fixpoint rigid_tail x y (xs ys : list nat) acc :=
  match xs, ys with
  | [], [] => Some acc
  | i :: u, j :: v =>
    match rigid_coord x y i j with
    | None => None
    | Some c => rigid_tail x y u v (if Nat.eqb i j then acc else LBoth acc c)
    end
  | _, _ => None
  end.

Definition rigid_tuple x y (xs ys : list nat) :=
  if list_eq_dec Nat.eq_dec xs ys then Some LTop else
  match xs, ys with
  | i :: u, j :: v =>
    match rigid_coord x y i j with
    | Some c => rigid_tail x y u v c
    | None => None
    end
  | _, _ => None
  end.

Definition rigid_check ctx r p :=
  rigid_typed ctx r &&
  match rigid_tuple (rx r) (ry r) (rxs r) (rys r) with
  | Some q => pure_check 1 (LArrow (rigid_hyp (rx r) (ry r)) q) p
  | None => false
  end.

Section RigidInterpretation.
Context {A : Type} (v : nat -> A) (x y : nat).
Local Abbreviation denote := (meaning (fun _ => v x = v y)).

Theorem rigid_coord_sound : forall i j c,
    rigid_coord x y i j = Some c -> denote c -> v i = v j.
Proof.
  intros i j c H. unfold rigid_coord in H.
  destruct (Nat.eqb i j) eqn:E.
  - apply Nat.eqb_eq in E. now subst.
  - destruct (_ || _) eqn:T; inversion H; subst. cbn [meaning].
    apply orb_true_iff in T. destruct T as [T|T]; apply andb_true_iff in T as [U W];
      apply Nat.eqb_eq in U, W; subst; auto.
Qed.

Theorem rigid_tail_sound : forall xs ys acc q,
    rigid_tail x y xs ys acc = Some q -> denote q ->
    denote acc /\ map v xs = map v ys.
Proof.
  induction xs as [|i xs IH]; intros [|j ys] acc q H D; cbn [rigid_tail] in H;
    try discriminate.
  - inversion H; subst. auto.
  - destruct (rigid_coord x y i j) as [c|] eqn:C; try discriminate.
    destruct (IH ys _ q H D) as [K R]. cbn [map]. rewrite R.
    destruct (Nat.eqb i j) eqn:E.
    + apply Nat.eqb_eq in E. subst. auto.
    + cbn [meaning] in K. destruct K as [K L].
      rewrite (rigid_coord_sound _ _ _ C L). auto.
Qed.

Theorem rigid_tuple_sound : forall xs ys q,
    rigid_tuple x y xs ys = Some q -> denote q -> map v xs = map v ys.
Proof.
  intros xs ys q H D. unfold rigid_tuple in H.
  destruct (list_eq_dec _ _ _) as [E|]; [now subst|].
  destruct xs as [|i xs], ys as [|j ys]; try discriminate.
  destruct (rigid_coord x y i j) as [c|] eqn:C; try discriminate.
  destruct (rigid_tail_sound _ _ _ _ H D) as [K R].
  cbn [map]. now rewrite R, (rigid_coord_sound _ _ _ C K).
Qed.
End RigidInterpretation.

Definition rigid_valid (r : rigid_law) :=
  forall (A B : Type) (v : nat -> A) (f : nat -> list A -> B),
    v (rx r) = v (ry r) -> f (rf r) (map v (rxs r)) = f (rg r) (map v (rys r)).

Theorem rigid_check_sound : forall ctx r p, rigid_check ctx r p = true ->
    (forall atom, body atom p) -> rigid_valid r.
Proof.
  intros ctx r p H P A B v f E. unfold rigid_check in H.
  apply andb_true_iff in H as [T H]. unfold rigid_typed in T.
  apply andb_true_iff in T as [T _]. apply andb_true_iff in T as [_ F].
  apply Nat.eqb_eq in F. destruct (rigid_tuple _ _ _ _) as [q|] eqn:C; try discriminate.
  pose proof (pure_check_sound _ _ _ H P (fun _ => v (rx r) = v (ry r))) as K.
  cbn [meaning] in K. rewrite F. f_equal.
  apply (rigid_tuple_sound v _ _ _ _ _ C). apply K.
  unfold rigid_hyp. destruct (Nat.eqb _ _); cbn [meaning]; auto.
Qed.

(* Inference only proposes an index for each formal. Recheck every
   binder against the resulting map, even if absent from the conclusion. *)
Definition rigid_hints (t : rigid_entry) (u : option rigid_entry) :=
  match t, u with
  | RigidValue i, Some (RigidValue j) => [(i,j)]
  | ROperation xs i, Some (ROperation ys j) => (i,j) :: combine xs ys
  | _, _ => []
  end.

Fixpoint rigid_bindings (formals ctx : list rigid_entry) explicit i args
    : option (list (nat * nat)) :=
  match formals with
  | [] => match args with [] => Some [] | _ => None end
  | t :: ts =>
    if match t with RSort _ => negb explicit | _ => false end then
      rigid_bindings ts ctx explicit (S i) args
    else
      match args with
      | [] => None
      | a :: rest =>
        match rigid_bindings ts ctx explicit (S i) rest with
        | None => None
        | Some m => Some ((i,a) :: rigid_hints t (nth_error ctx a) ++ m)
        end
      end
  end.

Definition rigid_entry_eq_dec : forall x y : rigid_entry, {x=y} + {x<>y}.
Proof. decide equality; try apply Nat.eq_dec. apply list_eq_dec, Nat.eq_dec. Defined.

Definition rigid_specialize (s : nat -> nat) t :=
  match t with
  | RSort u => RSort u
  | RigidValue i => RigidValue (s i)
  | ROperation xs i => ROperation (map s xs) (s i)
  end.

Fixpoint rigid_matches s ctx i formals :=
  match formals with
  | [] => true
  | t :: ts =>
    match nth_error ctx (s i) with
    | None => false
    | Some u => if rigid_entry_eq_dec (rigid_specialize s t) u
                then rigid_matches s ctx (S i) ts else false
    end
  end.

Definition rigid_law_eq_dec : forall x y : rigid_law, {x=y} + {x<>y}.
Proof. decide equality; try apply Nat.eq_dec; apply list_eq_dec, Nat.eq_dec. Defined.

Definition rigid_result (s : nat -> nat) prior x y :=
  RigidLaw x y (s (rf prior)) (map s (rxs prior)) (s (rg prior)) (map s (rys prior)).

Definition rigid_apply formals prior args ctx r p :=
  Nat.ltb (List.length args) 64 && rigid_typed formals prior && rigid_typed ctx r &&
  match rigid_bindings formals ctx (Nat.eqb (List.length formals) (List.length args)) 0 args with
  | None => false
  | Some m =>
    let s := pure_index m in
    rigid_matches s ctx 0 formals &&
    (if rigid_law_eq_dec (rigid_result s prior (rx r) (ry r)) r then
       match rigid_coord (rx r) (ry r) (s (rx prior)) (s (ry prior)) with
       | Some h => pure_check 1 (LArrow (rigid_hyp (rx r) (ry r)) (LBoth LTop h)) p
       | None => false
       end
     else false)
  end.

Theorem rigid_substitution : forall prior s x y, rigid_valid prior ->
    forall (A B : Type) (v : nat -> A) (f : nat -> list A -> B),
    v (s (rx prior)) = v (s (ry prior)) ->
    f (rf (rigid_result s prior x y)) (map v (rxs (rigid_result s prior x y))) =
    f (rg (rigid_result s prior x y)) (map v (rys (rigid_result s prior x y))).
Proof.
  intros prior s x y P A B v f H.
  cbn [rigid_result rf rg rxs rys]. rewrite !map_map.
  exact (P A B (fun i => v (s i)) (fun i => f (s i)) H).
Qed.

Theorem rigid_apply_sound : forall formals prior args ctx r p,
    rigid_apply formals prior args ctx r p = true -> rigid_valid prior ->
    (forall atom, body atom p) -> rigid_valid r.
Proof.
  intros formals prior args ctx r p H P K A B v f E.
  unfold rigid_apply in H. apply andb_true_iff in H as [_ H].
  destruct (rigid_bindings _ _ _ _ _) as [m|]; try discriminate.
  apply andb_true_iff in H as [_ H].
  destruct (rigid_law_eq_dec _ _) as [R|]; try discriminate.
  destruct (rigid_coord _ _ _ _) as [h|] eqn:C; try discriminate.
  pose proof (pure_check_sound _ _ _ H K (fun _ => v (rx r) = v (ry r))) as L.
  cbn [meaning] in L.
  assert (W : meaning (fun _ => v (rx r) = v (ry r)) (rigid_hyp (rx r) (ry r))).
  { unfold rigid_hyp. destruct (Nat.eqb _ _); cbn [meaning]; auto. }
  rewrite <- R. apply rigid_substitution; [exact P|].
  exact (rigid_coord_sound v _ _ _ _ _ C (proj2 (L W))).
Qed.

(* SCHEMA-029,067. For several variable equations, the negative
   occurrences determine the meaning of every token. Verify the actual
   path used for each positive equality without doing a graph search. *)
Definition endpoints := (nat * nat)%type.
Definition edge_table := list (nat * endpoints).
Definition edge_true := PImp PFalse PFalse.

Fixpoint edge_collect (hs : list endpoints) (p : prop) : edge_table :=
  match hs, p with
  | e :: tail, PImp (PEq _ (Var k) _) q => (k,e) :: edge_collect tail q
  | _ :: tail, PImp _ q => edge_collect tail q
  | _, _ => []
  end.

Definition edge_width (table : edge_table) :=
  List.length (nodup Nat.eq_dec (map fst table)).
Definition edge_same (e d : endpoints) :=
  (Nat.eqb (fst e) (fst d) && Nat.eqb (snd e) (snd d)) ||
  (Nat.eqb (fst e) (snd d) && Nat.eqb (snd e) (fst d)).

Definition edge_read (table : edge_table) (p : prop) : option endpoints :=
  match p with
  | PEq t (Var k) (Var 0) =>
    if ty_eqb t pure_token && Nat.ltb 0 k && Nat.leb k (edge_width table) then
      match find (fun z => Nat.eqb k (fst z)) table with
      | Some (_,e) =>
        match find (fun z => edge_same e (snd z)) table with
        | Some (j,_) => if Nat.eqb j k then Some e else None
        | None => None
        end
      | None => None
      end
    else None
  | _ => None
  end.

Definition edge_step table i p :=
  match edge_read table p with
  | Some (x,y) => if Nat.eqb i x then Some y else if Nat.eqb i y then Some x else None
  | None => None
  end.

Fixpoint edge_walk table i p :=
  match p with
  | PAnd a b =>
    match edge_step table i a with
    | Some j => edge_walk table j b
    | None => None
    end
  | _ => edge_step table i p
  end.

Definition edge_check table (positive : bool) (e : endpoints) p :=
  if Nat.eqb (fst e) (snd e) then prop_eqb p edge_true else
  match (if positive then edge_walk else edge_step) table (fst e) p with
  | Some j => Nat.eqb j (snd e)
  | None => false
  end.

(* The first element of the reversed list is the rightmost conjunct. *)
Fixpoint edge_goals table (es : list endpoints) p :=
  match es with
  | [] => prop_eqb p edge_true
  | [e] => edge_check table true e p
  | e :: tail =>
    match p with
    | PAnd a b => edge_goals table tail a && edge_check table true e b
    | _ => false
    end
  end.

Fixpoint edge_implies table (hs es : list endpoints) p :=
  match hs with
  | [] => edge_goals table es p
  | e :: tail =>
    match p with
    | PImp h q => edge_check table false e h && edge_implies table tail es q
    | _ => false
    end
  end.

Definition edge_proof hs es p :=
  let q := branch_body p in
  let table := edge_collect hs q in
  let width := edge_width table in
  Nat.leb (List.length hs) 32 &&
  pure_prefix p (if Nat.eqb width 0 then 0 else S width) &&
  edge_implies table hs es q.

Section EdgeSemantics.
Context {A : Type} (v : nat -> A).
Definition edge_holds (e : endpoints) := v (fst e) = v (snd e).
Definition edge_atom table p :=
  match edge_read table p with Some e => edge_holds e | None => False end.

Theorem edge_step_sound : forall table i p j, edge_step table i p = Some j ->
    (interpret (edge_atom table) p <-> v i = v j).
Proof.
  intros table i p j H. unfold edge_step in H.
  destruct (edge_read table p) as [[x y]|] eqn:E; try discriminate.
  assert (T : interpret (edge_atom table) p <-> v x = v y).
  { destruct p; try discriminate. cbn [interpret].
    unfold edge_atom. rewrite E. reflexivity. }
  rewrite T. destruct (Nat.eqb i x) eqn:X.
  - inversion H; subst. apply Nat.eqb_eq in X. now subst.
  - destruct (Nat.eqb i y) eqn:Y; inversion H; subst.
    apply Nat.eqb_eq in Y. subst. split; intro; symmetry; assumption.
Qed.

Theorem edge_walk_sound : forall table p i j, edge_walk table i p = Some j ->
    interpret (edge_atom table) p -> v i = v j.
Proof.
  intros table p. induction p; intros i j H D; cbn [edge_walk] in H;
    try solve [exact (proj1 (edge_step_sound table i _ j H) D)].
  destruct (edge_step table i p1) as [k|] eqn:K; try discriminate.
  cbn [interpret] in D. transitivity (v k).
  - exact (proj1 (edge_step_sound _ _ _ _ K) (proj1 D)).
  - exact (IHp2 _ _ H (proj2 D)).
Qed.

Theorem edge_implies_sound : forall table hs es p,
    edge_implies table hs es p = true ->
    interpret (edge_atom table) p -> Forall edge_holds hs -> Forall edge_holds es.
Proof.
  assert (pos : forall table e p, edge_check table true e p = true ->
      interpret (edge_atom table) p -> edge_holds e).
  { intros table [i j] p H D. unfold edge_check in H. cbn in H.
    unfold edge_holds. cbn. destruct (Nat.eqb i j) eqn:E.
    - apply Nat.eqb_eq in E. now subst.
    - destruct (edge_walk table i p) as [k|] eqn:K; try discriminate.
      apply Nat.eqb_eq in H. subst. exact (edge_walk_sound _ _ _ _ K D). }
  assert (neg : forall table e p, edge_check table false e p = true ->
      edge_holds e -> interpret (edge_atom table) p).
  { intros table [i j] p H D. unfold edge_check in H. cbn in H.
    unfold edge_holds in D. cbn in D. destruct (Nat.eqb i j) eqn:E.
    - apply prop_eqb_eq in H. subst. cbn [edge_true interpret]. auto.
    - destruct (edge_step table i p) as [k|] eqn:K; try discriminate.
      apply Nat.eqb_eq in H. subst. exact (proj2 (edge_step_sound _ _ _ _ K) D). }
  intros table hs es. induction hs as [|h hs IH]; intros p H P F.
  - cbn [edge_implies] in H. clear F. revert p H P.
    induction es as [|e es IH]; intros p H P; [constructor|].
    destruct es as [|d rest].
    + constructor; [exact (pos _ _ _ H P)|constructor].
    + destruct p; try discriminate. apply andb_true_iff in H as [L R].
      cbn [interpret] in P. constructor.
      * exact (pos _ _ _ R (proj2 P)).
      * exact (IH _ L (proj1 P)).
  - destruct p; try discriminate. apply andb_true_iff in H as [L R].
    inversion F; subst. apply (IH p2 R); [apply P; eapply neg; eauto|assumption].
Qed.

Theorem edge_proof_sound : forall hs es p, edge_proof hs es p = true ->
    (forall atom, body atom p) -> Forall edge_holds hs -> Forall edge_holds es.
Proof.
  intros hs es p H P. unfold edge_proof in H. apply andb_true_iff in H as [_ H].
  eapply edge_implies_sound; [exact H|apply branch_body_exact, P].
Qed.
End EdgeSemantics.

Record equations := Equations {
  eq_given : list endpoints;
  eq_f : nat; eq_xs : list nat;
  eq_g : nat; eq_ys : list nat
}.

Definition eq_typed ctx r :=
  Nat.leb (List.length ctx) 64 && rigid_scope [] ctx &&
  Nat.leb (List.length (eq_given r)) 32 &&
  forallb (fun e => match nth_error ctx (fst e) with
                    | Some (RigidValue a) => rigid_value ctx (snd e) a
                    | _ => false end) (eq_given r) &&
  match nth_error ctx (eq_f r) with
  | Some (ROperation args _) =>
    rigid_inputs ctx (eq_xs r) args && rigid_inputs ctx (eq_ys r) args
  | _ => false
  end && Nat.eqb (eq_f r) (eq_g r).

Definition eq_tuple (xs ys : list nat) :=
  if list_eq_dec Nat.eq_dec xs ys then [] else
  match combine xs ys with
  | [] => []
  | first :: rest =>
    rev (first :: filter (fun e => negb (Nat.eqb (fst e) (snd e))) rest)
  end.

Theorem eq_tuple_sound : forall (A : Type) (v : nat -> A) xs ys,
    List.length xs = List.length ys ->
    Forall (edge_holds v) (eq_tuple xs ys) -> map v xs = map v ys.
Proof.
  intros A v xs ys L H. unfold eq_tuple in H.
  destruct (list_eq_dec _ _ _) as [X|]; [now subst|].
  assert (F : Forall (edge_holds v) (combine xs ys)).
  { destruct (combine xs ys) as [|first rest]; [constructor|].
    apply Forall_forall. intros [i j] I.
    destruct (Nat.eq_dec i j) as [E|E]; [subst; reflexivity|].
    apply Forall_forall with (x := (i,j)) in H; [exact H|].
    rewrite <- in_rev. destruct I as [I|I]; [left; exact I|].
    right. apply filter_In. split; [exact I|]. cbn. now apply negb_true_iff, Nat.eqb_neq. }
  clear - F L. revert ys L F. induction xs as [|i xs IH]; intros [|j ys] L F; try discriminate.
  - reflexivity.
  - cbn [combine] in F. inversion F as [|e es E T]; subst.
    change (v i = v j) in E. cbn. rewrite E. f_equal. apply IH; [now injection L|exact T].
Qed.

Definition eq_valid r :=
  forall (A B : Type) (v : nat -> A) (f : nat -> list A -> B),
    Forall (edge_holds v) (eq_given r) ->
    f (eq_f r) (map v (eq_xs r)) = f (eq_g r) (map v (eq_ys r)).

Definition eq_single r :=
  match eq_given r with
  | [(x,y)] => Some (RigidLaw x y (eq_f r) (eq_xs r) (eq_g r) (eq_ys r))
  | _ => None
  end.

Theorem eq_single_sound : forall r single, eq_single r = Some single ->
    (eq_valid r <-> rigid_valid single).
Proof.
  intros [hs f xs g ys] s H. destruct hs as [|[x y] [|h t]]; try discriminate.
  inversion H; subst. unfold eq_valid, rigid_valid. cbn.
  split; intros P A B v op E; apply P.
  - constructor; [exact E|constructor].
  - inversion E. assumption.
Qed.

Definition eq_check ctx r p :=
  match eq_single r with
  | Some single => rigid_check ctx single p
  | None =>
    eq_typed ctx r && Nat.eqb (List.length (eq_xs r)) (List.length (eq_ys r)) &&
    edge_proof (eq_given r) (eq_tuple (eq_xs r) (eq_ys r)) p
  end.

Theorem eq_check_sound : forall ctx r p, eq_check ctx r p = true ->
    (forall atom, body atom p) -> eq_valid r.
Proof.
  intros ctx r p H P. unfold eq_check in H.
  destruct (eq_single r) as [single|] eqn:S.
  - apply (proj2 (eq_single_sound _ _ S)). exact (rigid_check_sound _ _ _ H P).
  - apply andb_true_iff in H as [T H]. apply andb_true_iff in T as [T L].
    unfold eq_typed in T. apply andb_true_iff in T as [_ F]. apply Nat.eqb_eq in L, F.
    intros A B v op E. rewrite F. f_equal.
    exact (eq_tuple_sound A v _ _ L (edge_proof_sound v _ _ _ H P E)).
Qed.

Definition eq_result (s : nat -> nat) prior hs :=
  Equations hs (s (eq_f prior)) (map s (eq_xs prior)) (s (eq_g prior)) (map s (eq_ys prior)).
Definition equations_eq_dec : forall x y : equations, {x=y} + {x<>y}.
Proof. decide equality; try apply Nat.eq_dec; apply list_eq_dec;
  try apply Nat.eq_dec; unfold endpoints; decide equality; apply Nat.eq_dec. Defined.

Definition eq_required (s : nat -> nat) hs :=
  rev ((0,0) :: map (fun e => (s (fst e), s (snd e))) hs).

Theorem eq_required_sound : forall A (v : nat -> A) s hs,
    Forall (edge_holds v) (eq_required s hs) ->
    Forall (edge_holds (fun i => v (s i))) hs.
Proof.
  intros A v s hs F. apply Forall_forall. intros [x y] H.
  apply Forall_forall with (x := (s x,s y)) in F; [exact F|].
  unfold eq_required. rewrite <- in_rev. right. apply in_map_iff. exists (x,y). auto.
Qed.

Definition eq_application formals prior args ctx r p :=
  Nat.ltb (List.length args) 64 && eq_typed formals prior && eq_typed ctx r &&
  match rigid_bindings formals ctx (Nat.eqb (List.length formals) (List.length args)) 0 args with
  | None => false
  | Some m =>
    let s := pure_index m in
    rigid_matches s ctx 0 formals &&
    (if equations_eq_dec (eq_result s prior (eq_given r)) r then
       edge_proof (eq_given r) (eq_required s (eq_given prior)) p
     else false)
  end.

Definition eq_apply formals prior args ctx r p :=
  match eq_single prior, eq_single r with
  | Some earlier, Some single => rigid_apply formals earlier args ctx single p
  | _, _ => eq_application formals prior args ctx r p
  end.

Theorem eq_apply_sound : forall formals prior args ctx r p,
    eq_apply formals prior args ctx r p = true -> eq_valid prior ->
    (forall atom, body atom p) -> eq_valid r.
Proof.
  intros formals prior args ctx r p H V P. unfold eq_apply in H.
  destruct (eq_single prior) as [earlier|] eqn:E.
  1: destruct (eq_single r) as [single|] eqn:S.
  { apply (proj2 (eq_single_sound _ _ S)).
    exact (rigid_apply_sound _ _ _ _ _ _ H (proj1 (eq_single_sound _ _ E) V) P). }
  all: unfold eq_application in H; apply andb_true_iff in H as [_ H];
    destruct (rigid_bindings _ _ _ _ _) as [m|]; try discriminate;
    apply andb_true_iff in H as [_ H];
    destruct (equations_eq_dec _ _) as [R|]; try discriminate;
    intros A B v op F;
    pose proof (eq_required_sound _ _ _ _ (edge_proof_sound v _ _ _ H P F)) as D;
    rewrite <- R; cbn [eq_result eq_f eq_g eq_xs eq_ys]; rewrite !map_map;
    exact (V A B (fun i => v (pure_index m i)) (fun i => op (pure_index m i)) D).
Qed.

(* When the actual of P in P |- P is a call equality, its prerequisite
   is the whole equality goal, conjoined on the right of truth. *)
Fixpoint fact_body n p : option prop :=
  match n, p with
  | 0, PAnd t q => if prop_eqb t edge_true then Some q else None
  | S k, PImp h q => option_map (PImp h) (fact_body k q)
  | _, _ => None
  end.

Theorem fact_body_sound : forall atom n p q, fact_body n p = Some q ->
    interpret atom p -> interpret atom q.
Proof.
  intros atom n. induction n as [|n IH]; intros p q H I; destruct p;
    cbn [fact_body] in H; try discriminate.
  - destruct (prop_eqb _ _); inversion H; subst. exact (proj2 I).
  - destruct (fact_body n p2) as [r|] eqn:E; inversion H; subst.
    cbn [interpret]. intro A. apply (IH p2 _ E). exact (I A).
Qed.

Definition eq_fact ctx r p :=
  let hs := eq_given r in
  let q := branch_body p in
  let table := edge_collect hs q in
  let width := edge_width table in
  eq_typed ctx r && Nat.eqb (List.length (eq_xs r)) (List.length (eq_ys r)) &&
  pure_prefix p (if Nat.eqb width 0 then 0 else S width) &&
  match fact_body (List.length hs) q with
  | Some b => edge_implies table hs (eq_tuple (eq_xs r) (eq_ys r)) b
  | None => false
  end.

Theorem eq_fact_sound : forall ctx r p, eq_fact ctx r p = true ->
    (forall atom, body atom p) -> eq_valid r.
Proof.
  intros ctx r p H P A B v op E. unfold eq_fact in H.
  apply andb_true_iff in H as [T H]. apply andb_true_iff in T as [T _].
  apply andb_true_iff in T as [T L]. unfold eq_typed in T.
  apply andb_true_iff in T as [_ F]. apply Nat.eqb_eq in L, F.
  destruct (fact_body _ _) as [q|] eqn:Q; try discriminate.
  rewrite F. f_equal. apply (eq_tuple_sound A v _ _ L).
  eapply edge_implies_sound; [exact H| |exact E].
  eapply fact_body_sound; [exact Q|apply branch_body_exact, P].
Qed.

(* SCHEMA-070 to SCHEMA-073 over a dependent context. A sequent is read at
   the values of its context. An opened binder extends those values by a
   member of its domain, and the premises keep reading the values before
   it. No step assumes that a domain is inhabited. *)
Definition entails (G : Type) (hs : list (G -> Prop)) (P : G -> Prop) : Prop :=
  forall g, Forall (fun h => h g) hs -> P g.

Inductive written : forall G : Type, list (G -> Prop) -> (G -> Prop) -> Prop :=
| written_assumption : forall G hs P, In P hs -> written G hs P
| written_binder : forall G (T : G -> Type) hs (P : forall g, T g -> Prop),
    written {g : G & T g} (map (fun h p => h (projT1 p)) hs)
      (fun p => P (projT1 p) (projT2 p)) ->
    written G hs (fun g => forall x : T g, P g x)
| written_premise : forall G hs (A B : G -> Prop),
    written G (hs ++ [A]) B -> written G hs (fun g => A g -> B g)
| written_lemma : forall G hs (L P : G -> Prop),
    entails G hs L -> written G (hs ++ [L]) P -> written G hs P.

Theorem written_sound : forall G hs P, written G hs P -> entails G hs P.
Proof.
  intros G hs P W.
  induction W as [G hs P I|G T hs P W IH|G hs A B W IH|G hs L P E W IH]; intros g F.
  - exact (proj1 (Forall_forall _ _) F P I).
  - intro x. apply (IH (existT _ g x)). apply (proj2 (Forall_map _ _ _)). exact F.
  - intro a. apply IH. apply Forall_app. split; [exact F|].
    constructor; [exact a|constructor].
  - apply IH. apply Forall_app. split; [exact F|].
    constructor; [exact (E g F)|constructor].
Qed.

(* SCHEMA-076. Guards of short-circuit evaluation as witnesses of reads.
   A read observes a value only where its condition holds, so its meaning
   elsewhere is arbitrary. The reader resolves `guard_witness w` to the
   w-th guard in scope: the second operand of an implication or a
   conjunction sees the conjuncts of the first, the second operand of a
   disjunction the conjuncts of the negation of the first (a negation
   unwrapped), the arms of a choice the condition and its negation, at
   most `depth` guards in all. The checker below is exactly that scoping;
   `guard_reads_sound` shows that a certificate it accepts has one truth
   value for every meaning of the reads outside their conditions. *)
Section GuardWitnesses.
  Context {V : Type} (v : nat -> bool) (atom : nat -> list V -> bool).

  Inductive gform : Type :=
  | GTop | GBot
  | GCond (c : nat)
  | GAtom (a : nat) (reads : list (nat * nat * nat))
  | GImp (p q : gform) | GAnd (p q : gform) | GOr (p q : gform) | GIff (p q : gform)
  | GChoice (c p q : gform).

  Fixpoint geval (rd : nat -> nat -> V) (f : gform) : bool :=
    match f with
    | GTop => true
    | GBot => false
    | GCond c => v c
    | GAtom a rs => atom a (map (fun x => rd (fst (fst x)) (snd x)) rs)
    | GImp p q => implb (geval rd p) (geval rd q)
    | GAnd p q => geval rd p && geval rd q
    | GOr p q => geval rd p || geval rd q
    | GIff p q => Bool.eqb (geval rd p) (geval rd q)
    | GChoice c p q => if geval rd c then geval rd p else geval rd q
    end.

  Fixpoint gconjuncts (g : gform) : list gform :=
    match g with
    | GAnd p q => gconjuncts p ++ gconjuncts q
    | _ => [g]
    end.

  Definition gnegation (g : gform) : gform :=
    match g with
    | GImp p GBot => p
    | _ => GImp g GBot
    end.

  Definition genter (depth : nat) (outer : list gform) (g : gform) : list gform :=
    firstn depth (outer ++ gconjuncts g).

  Definition gwitness (gs : list gform) (x : nat * nat * nat) : bool :=
    match nth_error gs (snd (fst x)) with
    | Some (GCond c) => Nat.eqb (fst (fst x)) c
    | _ => false
    end.

  Fixpoint gcheck (depth : nat) (gs : list gform) (f : gform) : bool :=
    match f with
    | GAtom _ rs => forallb (gwitness gs) rs
    | GImp p q | GAnd p q => gcheck depth gs p && gcheck depth (genter depth gs p) q
    | GOr p q => gcheck depth gs p && gcheck depth (genter depth gs (gnegation p)) q
    | GIff p q => gcheck depth gs p && gcheck depth gs q
    | GChoice c p q =>
        gcheck depth gs c && gcheck depth (genter depth gs c) p &&
        gcheck depth (genter depth gs (gnegation c)) q
    | _ => true
    end.

  Definition guards_hold (gs : list gform) :=
    forall w c, nth_error gs w = Some (GCond c) -> v c = true.

  Lemma gnegation_eval : forall rd g, geval rd (gnegation g) = negb (geval rd g).
  Proof.
    assert (D : forall b, implb b false = negb b) by (intros []; reflexivity).
    intros rd g. destruct g as [ | | c | a rs | p q | p q | p q | p q | c p q ];
      simpl; try reflexivity; try apply D.
    destruct q; simpl; try apply D.
    rewrite D, Bool.negb_involutive. reflexivity.
  Qed.

  Lemma gconjuncts_hold : forall rd g, geval rd g = true ->
      forall c, In (GCond c) (gconjuncts g) -> v c = true.
  Proof.
    intros rd g. induction g; simpl; intros E k I;
      try (destruct I as [H|[]]; inversion H; subst; exact E).
    apply andb_prop in E. destruct E as [E1 E2].
    apply in_app_or in I. destruct I as [I|I]; [exact (IHg1 E1 k I) | exact (IHg2 E2 k I)].
  Qed.

  Lemma nth_error_firstn_some : forall (A : Type) k (l : list A) w x,
      nth_error (firstn k l) w = Some x -> nth_error l w = Some x.
  Proof.
    intros A k. induction k as [|k IH]; intros l w x H.
    - destruct w; discriminate.
    - destruct l as [|y l]; [destruct w; discriminate|].
      destruct w; simpl in *; [exact H | exact (IH l w x H)].
  Qed.

  Lemma nth_error_app_some : forall (A : Type) (l1 l2 : list A) w x,
      nth_error (l1 ++ l2) w = Some x -> nth_error l1 w = Some x \/ In x l2.
  Proof.
    intros A l1. induction l1 as [|y l1 IH]; intros l2 w x H.
    - right. exact (nth_error_In l2 w H).
    - destruct w; simpl in *; [left; exact H | exact (IH l2 w x H)].
  Qed.

  Lemma genter_hold : forall rd depth gs g, guards_hold gs -> geval rd g = true ->
      guards_hold (genter depth gs g).
  Proof.
    intros rd depth gs g H E w c N.
    apply nth_error_firstn_some in N. apply nth_error_app_some in N.
    destruct N as [N|N]; [exact (H w c N) | exact (gconjuncts_hold rd g E c N)].
  Qed.

  Theorem guard_reads_sound : forall (rd1 rd2 : nat -> nat -> V),
      (forall c r, v c = true -> rd1 c r = rd2 c r) ->
      forall depth f gs, gcheck depth gs f = true -> guards_hold gs ->
      geval rd1 f = geval rd2 f.
  Proof.
    intros rd1 rd2 A depth f. induction f as [ | | c | a rs | p IHp q IHq | p IHp q IHq
      | p IHp q IHq | p IHp q IHq | c IHc p IHp q IHq ]; intros gs C H; simpl in *; try reflexivity.
    - f_equal. apply map_ext_in. intros [[c w] r] I. simpl.
      pose proof (proj1 (forallb_forall _ _) C _ I) as W. unfold gwitness in W. simpl in W.
      destruct (nth_error gs w) as [g|] eqn:N; [|discriminate].
      destruct g; try discriminate. apply Nat.eqb_eq in W. subst. apply A. exact (H _ _ N).
    - apply andb_prop in C. destruct C as [Cp Cq]. rewrite <- (IHp gs Cp H).
      destruct (geval rd1 p) eqn:E; simpl; [|reflexivity].
      exact (IHq _ Cq (genter_hold rd1 depth gs p H E)).
    - apply andb_prop in C. destruct C as [Cp Cq]. rewrite <- (IHp gs Cp H).
      destruct (geval rd1 p) eqn:E; simpl; [|reflexivity].
      exact (IHq _ Cq (genter_hold rd1 depth gs p H E)).
    - apply andb_prop in C. destruct C as [Cp Cq]. rewrite <- (IHp gs Cp H).
      destruct (geval rd1 p) eqn:E; simpl; [reflexivity|].
      apply (IHq _ Cq). apply (genter_hold rd1 depth gs (gnegation p) H).
      rewrite gnegation_eval, E. reflexivity.
    - apply andb_prop in C. destruct C as [Cp Cq].
      rewrite (IHp gs Cp H), (IHq gs Cq H). reflexivity.
    - apply andb_prop in C. destruct C as [C Cq]. apply andb_prop in C. destruct C as [Cc Cp].
      rewrite <- (IHc gs Cc H). destruct (geval rd1 c) eqn:E.
      + exact (IHp _ Cp (genter_hold rd1 depth gs c H E)).
      + apply (IHq _ Cq). apply (genter_hold rd1 depth gs (gnegation c) H).
        rewrite gnegation_eval, E. reflexivity.
  Qed.

  (* The refusals of the reader, as the checker computes them. *)
  Definition read0 := GAtom 0 [(0, 0, 0)].
  Theorem guard_scoping_refusals :
      gcheck 32 [] (GImp (GCond 0) (GAtom 0 [(0, 1, 0)])) = false /\
      gcheck 32 [] (GAnd (GImp (GCond 0) GTop) (GImp GTop read0)) = false /\
      gcheck 32 [] (GImp read0 (GCond 0)) = false /\
      gcheck 32 [] (GImp (GImp read0 GTop) (GCond 0)) = false /\
      gcheck 32 [] (GOr (GCond 0) read0) = false /\
      gcheck 32 [] (GImp (GCond 0) read0) = true /\
      gcheck 32 [] (GOr (GImp (GCond 0) GBot) read0) = true /\
      gcheck 32 [] (GChoice (GCond 0) read0 GTop) = true /\
      gcheck 32 [] (GChoice (GCond 0) GTop read0) = false.
  Proof. repeat split; reflexivity. Qed.

  (* Beyond the depth no further guard enters scope. *)
  Theorem guard_depth_bound : forall depth gs g, List.length (genter depth gs g) <= depth.
  Proof. intros. unfold genter. rewrite length_firstn. apply Nat.le_min_l. Qed.
End GuardWitnesses.

(* SCHEMA-068. An observation of the bound index under an existential
   is replaced by a universally quantified value restricted by facts the
   actual observation satisfies; the witness for every such value is then a
   witness for the actual call. *)
Theorem observed_call_witness : forall (I A : Type) (D : I -> Prop) (f : I -> A)
    (C : I -> A -> Prop) (P : I -> A -> Prop),
    (forall i, C i (f i)) ->
    (exists i, D i /\ forall y, C i y -> P i y) -> exists i, D i /\ P i (f i).
Proof. intros I A D f C P F [i [Di H]]. exists i. split; [exact Di | exact (H _ (F i))]. Qed.

(* SCHEMA-012, SCHEMA-031. Each distinct call of a function parameter
   of a quotient Law is a universal slot related to the other calls only by
   congruence; the actual calls are one instance of those slots. *)
Definition call_congruent {X Y : Type} (xs : list X) (ys : list Y) :=
  List.length xs = List.length ys /\
  forall i j x, nth_error xs i = Some x -> nth_error xs j = Some x -> nth_error ys i = nth_error ys j.

Theorem quotient_call_slots : forall (X Y : Type) (f : X -> Y) (Q : list Y -> Prop) xs,
    (forall ys, call_congruent xs ys -> Q ys) -> Q (map f xs).
Proof.
  intros X Y f Q xs H. apply H. split; [now rewrite length_map|].
  intros i j x Hi Hj. rewrite !nth_error_map, Hi, Hj. reflexivity.
Qed.

(* SCHEMA-029. Equations derived from the premises by reflexivity,
   symmetry, transitivity and congruence at any type, bounded or not, are
   true wherever the premises are. *)
Inductive congruence_derivable (E : forall A : Type, A -> A -> Prop) : forall A : Type, A -> A -> Prop :=
| CD_premise A x y : E A x y -> congruence_derivable E A x y
| CD_refl A x : congruence_derivable E A x x
| CD_sym A x y : congruence_derivable E A x y -> congruence_derivable E A y x
| CD_trans A x y z : congruence_derivable E A x y -> congruence_derivable E A y z ->
    congruence_derivable E A x z
| CD_apply A B (f : A -> B) x y : congruence_derivable E A x y -> congruence_derivable E B (f x) (f y).

Theorem congruence_derivable_sound : forall E, (forall A x y, E A x y -> x = y) ->
    forall A x y, congruence_derivable E A x y -> x = y.
Proof.
  intros E P A x y D. induction D; subst; auto.
Qed.

Theorem congruence_arguments : forall E (A B C : Type) (g : A -> B -> C) x1 y1 x2 y2,
    congruence_derivable E A x1 y1 -> congruence_derivable E B x2 y2 ->
    congruence_derivable E C (g x1 x2) (g y1 y2).
Proof.
  intros E A B C g x1 y1 x2 y2 D1 D2.
  apply (CD_trans E C _ (g y1 x2)).
  - exact (CD_apply E A C (fun a => g a x2) x1 y1 D1).
  - exact (CD_apply E B C (g y1) x2 y2 D2).
Qed.

(* SCHEMA-027. `@Z(e)` of a natural is the order- and operation-
   preserving embedding; `@N(e)` of an integer is defined at a nonnegative
   value only, where it is the inverse. *)
Theorem integer_conversion_embedding : forall a b : nat,
    ((a < b)%nat <-> (Z.of_nat a < Z.of_nat b)%Z) /\
    ((a <= b)%nat <-> (Z.of_nat a <= Z.of_nat b)%Z) /\
    (a = b <-> Z.of_nat a = Z.of_nat b) /\
    Z.of_nat (a + b) = (Z.of_nat a + Z.of_nat b)%Z /\
    Z.of_nat (a * b) = (Z.of_nat a * Z.of_nat b)%Z /\
    (0 <= Z.of_nat a)%Z.
Proof. intros a b. repeat split; intros; lia. Qed.

Theorem natural_conversion_inverse : forall z : Z, (0 <= z)%Z -> Z.of_nat (Z.to_nat z) = z.
Proof. intros z H. lia. Qed.

(* SCHEMA-007. The extracted check of a `bool` split. A Law over
   propositions, `bool` parameters and predicates of `bool` arguments is
   split, as `Cases::specialize` does, on every mentioned `bool` parameter
   in context order, true before false. Each closed application is one
   atom. The kernel goal must be that conjunction of cases, up to a
   renaming of its atoms (`pure_check`). *)
Inductive case_entry := CaseProp | CaseFlag | CasePredicate (arity : nat).
Inductive flag_arg := FlagSlot (i : nat) | FlagValue (b : bool).
Inductive case_form :=
| CaseAtom (i : nat)
| CaseApp (k : nat) (args : list flag_arg)
| CaseTop
| CaseBottom
| CaseArrow (a b : case_form)
| CaseBoth (a b : case_form)
| CaseEither (a b : case_form)
| CaseIff (a b : case_form).

Definition flag_value (bv : nat -> bool) (a : flag_arg) :=
  match a with FlagSlot i => bv i | FlagValue b => b end.

Fixpoint case_meaning (pv : nat -> Prop) (fv : nat -> list bool -> Prop) (bv : nat -> bool)
    (f : case_form) : Prop :=
  match f with
  | CaseAtom i => pv i
  | CaseApp k args => fv k (map (flag_value bv) args)
  | CaseTop => True
  | CaseBottom => False
  | CaseArrow a b => case_meaning pv fv bv a -> case_meaning pv fv bv b
  | CaseBoth a b => case_meaning pv fv bv a /\ case_meaning pv fv bv b
  | CaseEither a b => case_meaning pv fv bv a \/ case_meaning pv fv bv b
  | CaseIff a b => case_meaning pv fv bv a <-> case_meaning pv fv bv b
  end.

Definition flag_put i c (a : flag_arg) :=
  match a with FlagSlot j => if Nat.eqb i j then FlagValue c else a | FlagValue _ => a end.
Definition flag_mentions i (a : flag_arg) :=
  match a with FlagSlot j => Nat.eqb i j | FlagValue _ => false end.

Fixpoint case_subst i c f :=
  match f with
  | CaseApp k args => CaseApp k (map (flag_put i c) args)
  | CaseArrow a b => CaseArrow (case_subst i c a) (case_subst i c b)
  | CaseBoth a b => CaseBoth (case_subst i c a) (case_subst i c b)
  | CaseEither a b => CaseEither (case_subst i c a) (case_subst i c b)
  | CaseIff a b => CaseIff (case_subst i c a) (case_subst i c b)
  | _ => f
  end.

Fixpoint case_mentions i f :=
  match f with
  | CaseApp _ args => existsb (flag_mentions i) args
  | CaseArrow a b | CaseBoth a b | CaseEither a b | CaseIff a b =>
      case_mentions i a || case_mentions i b
  | _ => false
  end.

Fixpoint case_split (flags : list nat) f :=
  match flags with
  | [] => f
  | i :: rest =>
      if case_mentions i f
      then CaseBoth (case_split rest (case_subst i true f)) (case_split rest (case_subst i false f))
      else case_split rest f
  end.

Lemma case_subst_agree : forall pv fv bv i c f, bv i = c ->
    (case_meaning pv fv bv (case_subst i c f) <-> case_meaning pv fv bv f).
Proof.
  intros pv fv bv i c f E.
  induction f as [j|k args| | |a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa b IHb];
    cbn [case_subst case_meaning]; try reflexivity; try (rewrite IHa, IHb; reflexivity).
  rewrite map_map. replace (map (fun x => flag_value bv (flag_put i c x)) args)
    with (map (flag_value bv) args); [reflexivity|].
  apply map_ext. intros [j|b]; [|reflexivity]. cbn [flag_put].
  destruct (Nat.eqb_spec i j) as [<-|_]; cbn [flag_value]; [now rewrite E|reflexivity].
Qed.

(* Both values of a mentioned flag are cases, so the split is sufficient. *)
Theorem case_split_sound : forall flags f pv fv bv,
    case_meaning pv fv bv (case_split flags f) -> case_meaning pv fv bv f.
Proof.
  induction flags as [|i rest IH]; intros f pv fv bv H; cbn [case_split] in H; [exact H|].
  destruct (case_mentions i f).
  - cbn [case_meaning] in H. destruct H as [T F]. destruct (bv i) eqn:E.
    + apply (case_subst_agree pv fv bv i true f E). exact (IH _ _ _ _ T).
    + apply (case_subst_agree pv fv bv i false f E). exact (IH _ _ _ _ F).
  - exact (IH _ _ _ _ H).
Qed.

Inductive closed_atom := ClosedProp (i : nat) | ClosedApp (k : nat) (values : list bool).
Definition closed_atom_eq_dec : forall x y : closed_atom, {x = y} + {x <> y}.
Proof. decide equality; first [apply Nat.eq_dec | apply (list_eq_dec bool_dec)]. Defined.

Definition flag_literal (a : flag_arg) :=
  match a with FlagValue b => Some b | FlagSlot _ => None end.
Fixpoint flag_literals (args : list flag_arg) : option (list bool) :=
  match args with
  | [] => Some []
  | a :: rest =>
      match flag_literal a, flag_literals rest with
      | Some b, Some bs => Some (b :: bs)
      | _, _ => None
      end
  end.

Fixpoint case_atoms f : list closed_atom :=
  match f with
  | CaseAtom i => [ClosedProp i]
  | CaseApp k args => match flag_literals args with Some vs => [ClosedApp k vs] | None => [] end
  | CaseArrow a b | CaseBoth a b | CaseEither a b | CaseIff a b => case_atoms a ++ case_atoms b
  | _ => []
  end.

Fixpoint closed_position (atoms : list closed_atom) x : nat :=
  match atoms with
  | [] => 0
  | y :: ys => if closed_atom_eq_dec x y then 0 else S (closed_position ys x)
  end.

Fixpoint case_logical atoms f : option logical :=
  match f with
  | CaseAtom i => Some (LSlot (closed_position atoms (ClosedProp i)))
  | CaseApp k args =>
      match flag_literals args with
      | Some vs => Some (LSlot (closed_position atoms (ClosedApp k vs)))
      | None => None
      end
  | CaseTop => Some LTop
  | CaseBottom => Some LBottom
  | CaseArrow a b =>
      match case_logical atoms a, case_logical atoms b with Some x, Some y => Some (LArrow x y) | _, _ => None end
  | CaseBoth a b =>
      match case_logical atoms a, case_logical atoms b with Some x, Some y => Some (LBoth x y) | _, _ => None end
  | CaseEither a b =>
      match case_logical atoms a, case_logical atoms b with Some x, Some y => Some (LEither x y) | _, _ => None end
  | CaseIff a b =>
      match case_logical atoms a, case_logical atoms b with Some x, Some y => Some (LIff x y) | _, _ => None end
  end.

Definition closed_meaning pv (fv : nat -> list bool -> Prop) (atoms : list closed_atom) n : Prop :=
  match nth_error atoms n with
  | Some (ClosedProp i) => pv i
  | Some (ClosedApp k vs) => fv k vs
  | None => False
  end.

Lemma closed_position_found : forall atoms x, In x atoms -> nth_error atoms (closed_position atoms x) = Some x.
Proof.
  induction atoms as [|y ys IH]; intros x I; [destruct I|].
  cbn [closed_position]. destruct (closed_atom_eq_dec x y) as [->|N]; [reflexivity|].
  cbn [nth_error]. apply IH. destruct I as [E|I]; [exfalso; exact (N (eq_sym E))|exact I].
Qed.

Lemma flag_literals_value : forall bv args vs, flag_literals args = Some vs -> map (flag_value bv) args = vs.
Proof.
  intros bv args. induction args as [|a rest IH]; intros vs H; cbn [flag_literals] in H.
  - injection H as <-. reflexivity.
  - destruct a as [j|b]; cbn [flag_literal] in H; [discriminate|].
    destruct (flag_literals rest) as [bs|]; [|discriminate].
    injection H as <-. cbn [map flag_value]. now rewrite (IH bs eq_refl).
Qed.

(* A closed case means what its atoms mean, whatever the flags. *)
Theorem case_logical_sound : forall pv fv bv atoms f s,
    (forall x, In x (case_atoms f) -> In x atoms) -> case_logical atoms f = Some s ->
    (meaning (closed_meaning pv fv atoms) s <-> case_meaning pv fv bv f).
Proof.
  intros pv fv bv atoms f.
  induction f as [i|k args| | |a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa b IHb];
    intros s I H; cbn [case_logical] in H.
  5-8: destruct (case_logical atoms a) as [x|] eqn:X; [|discriminate];
    destruct (case_logical atoms b) as [y|] eqn:Y; [|discriminate];
    injection H as <-; cbn [meaning case_meaning];
    rewrite (IHa x (fun z Z => I z (in_or_app _ _ _ (or_introl Z))) eq_refl),
            (IHb y (fun z Z => I z (in_or_app _ _ _ (or_intror Z))) eq_refl);
    reflexivity.
  - injection H as <-. cbn [meaning case_meaning]. unfold closed_meaning.
    rewrite (closed_position_found atoms (ClosedProp i)); [reflexivity|].
    apply I. left. reflexivity.
  - destruct (flag_literals args) as [vs|] eqn:L; [|discriminate]. injection H as <-.
    cbn [meaning case_meaning]. unfold closed_meaning.
    rewrite (closed_position_found atoms (ClosedApp k vs)).
    + now rewrite (flag_literals_value bv args vs L).
    + apply I. cbn [case_atoms]. rewrite L. left. reflexivity.
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
Qed.

Definition flag_typed (ctx : list case_entry) (a : flag_arg) :=
  match a with
  | FlagSlot i => match nth_error ctx i with Some CaseFlag => true | _ => false end
  | FlagValue _ => true
  end.

Fixpoint case_typed ctx f :=
  match f with
  | CaseAtom i => match nth_error ctx i with Some CaseProp => true | _ => false end
  | CaseApp k args =>
      match nth_error ctx k with
      | Some (CasePredicate n) => Nat.eqb n (List.length args) && forallb (flag_typed ctx) args
      | _ => false
      end
  | CaseTop | CaseBottom => true
  | CaseArrow a b | CaseBoth a b | CaseEither a b | CaseIff a b => case_typed ctx a && case_typed ctx b
  end.

Fixpoint case_flags (ctx : list case_entry) (i : nat) : list nat :=
  match ctx with
  | [] => []
  | CaseFlag :: rest => i :: case_flags rest (S i)
  | _ :: rest => case_flags rest (S i)
  end.

Definition case_statement hs q := fold_right CaseArrow q hs.

(* At most twelve flags: 4096 cases bound the work of one check. *)
Definition case_split_check ctx hs q goal :=
  Nat.leb (List.length ctx) 64 && Nat.leb (List.length (case_flags ctx 0)) 12 &&
  forallb (case_typed ctx) (q :: hs) &&
  (let cases := case_split (case_flags ctx 0) (case_statement hs q) in
   let atoms := nodup closed_atom_eq_dec (case_atoms cases) in
   match case_logical atoms cases with
   | Some s => pure_check (List.length atoms) s goal
   | None => false
   end).

Theorem case_split_check_sound : forall ctx hs q goal,
    case_split_check ctx hs q goal = true -> (forall atom, body atom goal) ->
    forall pv fv bv, case_meaning pv fv bv (case_statement hs q).
Proof.
  intros ctx hs q goal H B pv fv bv. unfold case_split_check in H.
  repeat rewrite andb_true_iff in H. destruct H as [_ H]. cbv zeta in H.
  remember (case_split (case_flags ctx 0) (case_statement hs q)) as cases eqn:C.
  remember (nodup closed_atom_eq_dec (case_atoms cases)) as atoms eqn:A.
  destruct (case_logical atoms cases) as [s|] eqn:L; [|discriminate].
  apply (case_split_sound (case_flags ctx 0)). rewrite <- C.
  apply (proj1 (case_logical_sound pv fv bv atoms cases s
    (fun x X => eq_ind_r (fun l => In x l) (proj2 (nodup_In _ _ _) X) A) L)).
  exact (pure_check_sound _ _ _ H B (closed_meaning pv fv atoms)).
Qed.

(* SCHEMA-029, SCHEMA-010. The extracted check of finite-index
   identification. Indices of `@Fin<n>` over natural parameters, functions
   and predicates of such indices, premises that equate two indices or
   their values, or apply a predicate. A finite index is its value
   (`finite_index_by_value`), so a function of indices is a function of
   their values. The conclusion must follow by linking the indices through
   the equations: two values, two calls of one function, or a predicate at
   arguments linked to those of a premise. *)
Inductive index_entry := IndexOther | IndexOf (bound : nat)
| IndexFunction (bounds : list nat) | IndexPredicate (bounds : list nat).
Inductive index_fact := IndexEq (a b : nat) | IndexHolds (p : nat) (xs : list nat).
Inductive index_goal := GoalValues (a b : nat) | GoalCalls (f : nat) (xs ys : list nat)
| GoalHolds (p : nat) (ys : list nat).

Definition index_fact_holds (iv : nat -> nat) (pv : nat -> list nat -> Prop) h :=
  match h with
  | IndexEq a b => iv a = iv b
  | IndexHolds p xs => pv p (map iv xs)
  end.
Definition index_goal_holds {A : Type} (iv : nat -> nat) (fv : nat -> list nat -> A)
    (pv : nat -> list nat -> Prop) g :=
  match g with
  | GoalValues a b => iv a = iv b
  | GoalCalls f xs ys => fv f (map iv xs) = fv f (map iv ys)
  | GoalHolds p ys => pv p (map iv ys)
  end.

Fixpoint index_equations (hs : list index_fact) : list (nat * nat) :=
  match hs with
  | [] => []
  | IndexEq a b :: rest => (a, b) :: index_equations rest
  | _ :: rest => index_equations rest
  end.

Definition index_step (eqs : list (nat * nat)) (seen : list nat) :=
  flat_map (fun e => if existsb (Nat.eqb (fst e)) seen then [snd e]
                     else if existsb (Nat.eqb (snd e)) seen then [fst e] else []) eqs.
Fixpoint index_closure (fuel : nat) eqs (seen : list nat) :=
  match fuel with
  | 0 => seen
  | S k => index_closure k eqs (nodup Nat.eq_dec (seen ++ index_step eqs seen))
  end.
Definition index_linked eqs a b :=
  existsb (Nat.eqb b) (index_closure (List.length eqs) eqs [a]).
Fixpoint index_all_linked eqs (xs ys : list nat) :=
  match xs, ys with
  | [], [] => true
  | x :: u, y :: w => index_linked eqs x y && index_all_linked eqs u w
  | _, _ => false
  end.

Definition index_arguments ctx (bounds xs : list nat) :=
  Nat.eqb (List.length bounds) (List.length xs) &&
  forallb (fun p => match nth_error ctx (snd p) with
                    | Some (IndexOf b) => Nat.eqb b (fst p)
                    | _ => false
                    end) (combine bounds xs).
Definition index_slot ctx a :=
  match nth_error ctx a with Some (IndexOf _) => true | _ => false end.
Definition index_fact_typed ctx h :=
  match h with
  | IndexEq a b => index_slot ctx a && index_slot ctx b
  | IndexHolds p xs =>
      match nth_error ctx p with Some (IndexPredicate bs) => index_arguments ctx bs xs | _ => false end
  end.
Definition index_goal_typed ctx g :=
  match g with
  | GoalValues a b => index_slot ctx a && index_slot ctx b
  | GoalCalls f xs ys =>
      match nth_error ctx f with
      | Some (IndexFunction bs) => index_arguments ctx bs xs && index_arguments ctx bs ys
      | _ => false
      end
  | GoalHolds p ys =>
      match nth_error ctx p with Some (IndexPredicate bs) => index_arguments ctx bs ys | _ => false end
  end.

Definition index_check ctx hs g :=
  Nat.leb (List.length ctx) 64 && Nat.leb (List.length hs) 32 &&
  forallb (index_fact_typed ctx) hs && index_goal_typed ctx g &&
  let eqs := index_equations hs in
  match g with
  | GoalValues a b => index_linked eqs a b
  | GoalCalls _ xs ys => index_all_linked eqs xs ys
  | GoalHolds p ys =>
      existsb (fun h => match h with
                        | IndexHolds q xs => Nat.eqb p q && index_all_linked eqs xs ys
                        | IndexEq _ _ => false
                        end) hs
  end.

(* The closure links slots whose values are equal, at any type of values. *)
Lemma closure_value : forall (A : Type) (value : nat -> A) eqs,
    (forall e, In e eqs -> value (fst e) = value (snd e)) ->
    forall fuel a seen, (forall x, In x seen -> value x = value a) ->
    forall x, In x (index_closure fuel eqs seen) -> value x = value a.
Proof.
  intros A value eqs E fuel. induction fuel as [|k IH]; intros a seen S; [exact S|].
  cbn [index_closure]. apply IH. intros x I.
  apply nodup_In, in_app_or in I. destruct I as [I|I]; [exact (S x I)|].
  unfold index_step in I. apply in_flat_map in I. destruct I as [[u w] [Ie Ix]].
  pose proof (E (u, w) Ie) as V. cbn [fst snd] in Ix, V.
  destruct (existsb (Nat.eqb u) seen) eqn:U.
  - destruct Ix as [<-|[]]. apply existsb_exists in U. destruct U as [y [Y B]].
    apply Nat.eqb_eq in B. subst y. rewrite <- V. exact (S u Y).
  - destruct (existsb (Nat.eqb w) seen) eqn:W; [|destruct Ix].
    destruct Ix as [<-|[]]. apply existsb_exists in W. destruct W as [y [Y B]].
    apply Nat.eqb_eq in B. subst y. rewrite V. exact (S w Y).
Qed.

Lemma linked_value : forall (A : Type) (value : nat -> A) eqs a b,
    (forall e, In e eqs -> value (fst e) = value (snd e)) ->
    index_linked eqs a b = true -> value a = value b.
Proof.
  intros A value eqs a b E L. unfold index_linked in L. apply existsb_exists in L.
  destruct L as [y [Y B]]. apply Nat.eqb_eq in B. subst y. symmetry.
  apply (closure_value A value eqs E (List.length eqs) a [a]); [|exact Y].
  intros x [<-|[]]. reflexivity.
Qed.

Section IndexSemantics.
  Context (iv : nat -> nat) (pv : nat -> list nat -> Prop).

  Lemma index_equations_hold : forall hs, Forall (index_fact_holds iv pv) hs ->
      forall e, In e (index_equations hs) -> iv (fst e) = iv (snd e).
  Proof.
    induction hs as [|h hs IH]; intros F e I; [destruct I|].
    inversion F as [|? ? Hh Hs]; subst.
    destruct h as [a b|p xs]; cbn [index_equations] in I; [|exact (IH Hs e I)].
    destruct I as [<-|I]; [exact Hh|exact (IH Hs e I)].
  Qed.

  Lemma index_closure_value : forall eqs, (forall e, In e eqs -> iv (fst e) = iv (snd e)) ->
      forall fuel a seen, (forall x, In x seen -> iv x = iv a) ->
      forall x, In x (index_closure fuel eqs seen) -> iv x = iv a.
  Proof. exact (closure_value nat iv). Qed.

  Lemma index_linked_value : forall eqs a b, (forall e, In e eqs -> iv (fst e) = iv (snd e)) ->
      index_linked eqs a b = true -> iv a = iv b.
  Proof. exact (linked_value nat iv). Qed.

  Lemma index_all_linked_values : forall eqs xs ys, (forall e, In e eqs -> iv (fst e) = iv (snd e)) ->
      index_all_linked eqs xs ys = true -> map iv xs = map iv ys.
  Proof.
    intros eqs xs. induction xs as [|x xs IH]; intros [|y ys] E L; cbn [index_all_linked] in L;
      try discriminate; [reflexivity|].
    apply andb_true_iff in L as [L R]. cbn [map].
    rewrite (index_linked_value eqs x y E L), (IH ys E R). reflexivity.
  Qed.
End IndexSemantics.

Theorem index_check_sound : forall ctx hs g, index_check ctx hs g = true ->
    forall (A : Type) iv (fv : nat -> list nat -> A) pv,
    Forall (index_fact_holds iv pv) hs -> index_goal_holds iv fv pv g.
Proof.
  intros ctx hs g C A iv fv pv F. unfold index_check in C.
  repeat rewrite andb_true_iff in C. destruct C as [_ C]. cbv zeta in C.
  pose proof (index_equations_hold iv pv hs F) as E.
  destruct g as [a b|f xs ys|p ys]; cbn [index_goal_holds].
  - exact (index_linked_value iv _ a b E C).
  - now rewrite (index_all_linked_values iv _ xs ys E C).
  - apply existsb_exists in C. destruct C as [h [I M]].
    destruct h as [u w|q xs]; [discriminate|]. apply andb_true_iff in M as [P L].
    apply Nat.eqb_eq in P. subst q.
    rewrite <- (index_all_linked_values iv _ xs ys E L).
    exact (proj1 (Forall_forall _ _) F _ I).
Qed.

(* SCHEMA-060, CXXTYPE-016. The extracted check of a whole equality of two
   sequences. A premise equates two sequences or two sizes, or states the
   reads of two sequences equal at every index, below both sizes or as total
   branch expressions. Any other universal premise is of no use here. The
   slot of a sequence also numbers its size, and every other natural term has
   a number past the slots. The conclusion must follow by linking sequences
   through equations and through pairs whose reads are equal and whose sizes
   are linked. Equal reads alone link nothing (`guarded_reads_need_sizes`). *)
Inductive sequence_fact :=
| SequenceSame (a b : nat) | SequenceSizes (x y : nat)
| SequenceBelow (a b : nat) | SequenceTotal (a b : nat) | SequenceOther.

Definition sequence_size {V : Type} slots (sv : nat -> list V) (nv : nat -> nat) x :=
  if Nat.ltb x slots then List.length (sv x) else nv x.

Definition sequence_fact_holds {V : Type} slots (sv : nat -> list V) (nv : nat -> nat) h : Prop :=
  match h with
  | SequenceSame a b => sv a = sv b
  | SequenceSizes x y => sequence_size slots sv nv x = sequence_size slots sv nv y
  | SequenceBelow a b => forall i, i < List.length (sv a) /\ i < List.length (sv b) ->
      forall v w, nth_error (sv a) i = Some v -> nth_error (sv b) i = Some w -> v = w
  | SequenceTotal a b => exists x y : nat -> V,
      (forall i v, nth_error (sv a) i = Some v -> x i = v) /\
      (forall i v, nth_error (sv b) i = Some v -> y i = v) /\ forall i, x i = y i
  | SequenceOther => True
  end.

Definition sequence_fact_typed slots h :=
  match h with
  | SequenceSame a b | SequenceBelow a b | SequenceTotal a b => Nat.ltb a slots && Nat.ltb b slots
  | SequenceSizes _ _ | SequenceOther => true
  end.

Definition sequence_sizes (hs : list sequence_fact) : list (nat * nat) :=
  flat_map (fun h => match h with SequenceSame a b | SequenceSizes a b => [(a, b)] | _ => [] end) hs.

Definition sequence_links (hs : list sequence_fact) : list (nat * nat) :=
  flat_map (fun h => match h with
                     | SequenceSame a b => [(a, b)]
                     | SequenceBelow a b | SequenceTotal a b =>
                         if index_linked (sequence_sizes hs) a b then [(a, b)] else []
                     | SequenceSizes _ _ | SequenceOther => []
                     end) hs.

Definition sequence_check slots hs a b :=
  Nat.leb slots 64 && Nat.leb (List.length hs) 128 && forallb (sequence_fact_typed slots) hs &&
  Nat.ltb a slots && Nat.ltb b slots && index_linked (sequence_links hs) a b.

Lemma sequence_sizes_hold : forall slots hs (V : Type) (sv : nat -> list V) nv,
    forallb (sequence_fact_typed slots) hs = true ->
    Forall (sequence_fact_holds slots sv nv) hs ->
    forall e, In e (sequence_sizes hs) ->
      sequence_size slots sv nv (fst e) = sequence_size slots sv nv (snd e).
Proof.
  intros slots hs V sv nv T F e I. unfold sequence_sizes in I. apply in_flat_map in I as [h [Ih Ie]].
  pose proof (proj1 (Forall_forall _ _) F h Ih) as H.
  pose proof (proj1 (forallb_forall _ _) T h Ih) as D.
  destruct h as [c d|x y|c d|c d|]; cbn [In sequence_fact_holds sequence_fact_typed] in Ie, H, D;
    try contradiction; destruct Ie as [<-|[]]; cbn [fst snd]; [|exact H].
  apply andb_true_iff in D as [Dc Dd]. unfold sequence_size. now rewrite Dc, Dd, H.
Qed.

(* The decoder numbers the literal zero beyond the sequence slots. A path
   from each size to that literal leaves no index at which to compare reads. *)
Definition sequence_empty slots hs a b zero :=
  Nat.leb slots 64 && Nat.leb (List.length hs) 128 && forallb (sequence_fact_typed slots) hs &&
  Nat.ltb a slots && Nat.ltb b slots && Nat.leb slots zero &&
  index_linked (sequence_sizes hs) a zero && index_linked (sequence_sizes hs) b zero.

Theorem sequence_empty_sound : forall slots hs a b zero, sequence_empty slots hs a b zero = true ->
    forall (V : Type) (sv : nat -> list V) nv,
    nv zero = 0 -> Forall (sequence_fact_holds slots sv nv) hs -> sv a = sv b.
Proof.
  intros slots hs a b zero C V sv nv Z F. unfold sequence_empty in C.
  repeat rewrite andb_true_iff in C. destruct C as [[[[[[_ T] A] B] D] L] R].
  pose proof (sequence_sizes_hold slots hs V sv nv T F) as S.
  pose proof (linked_value nat (sequence_size slots sv nv) _ a zero S L) as X.
  pose proof (linked_value nat (sequence_size slots sv nv) _ b zero S R) as Y.
  apply Nat.leb_le in D. apply Nat.ltb_ge in D.
  unfold sequence_size in X, Y. rewrite A, D, Z in X. rewrite B, D, Z in Y.
  apply length_zero_iff_nil in X. apply length_zero_iff_nil in Y. now rewrite X, Y.
Qed.

Theorem sequence_check_sound : forall slots hs a b, sequence_check slots hs a b = true ->
    forall (V : Type) (sv : nat -> list V) nv,
    Forall (sequence_fact_holds slots sv nv) hs -> sv a = sv b.
Proof.
  intros slots hs a b C V sv nv F. unfold sequence_check in C.
  repeat rewrite andb_true_iff in C. destruct C as [[[[_ T] _] _] L].
  pose proof (sequence_sizes_hold slots hs V sv nv T F) as S.
  assert (N : forall c d, Nat.ltb c slots && Nat.ltb d slots = true ->
              index_linked (sequence_sizes hs) c d = true -> List.length (sv c) = List.length (sv d)).
  { intros c d K J. apply andb_true_iff in K as [Kc Kd].
    pose proof (linked_value nat (sequence_size slots sv nv) _ c d S J) as Q.
    unfold sequence_size in Q. now rewrite Kc, Kd in Q. }
  apply (linked_value (list V) sv (sequence_links hs)); [|exact L].
  intros e I. unfold sequence_links in I. apply in_flat_map in I as [h [Ih Ie]].
  pose proof (proj1 (Forall_forall _ _) F h Ih) as H.
  pose proof (proj1 (forallb_forall _ _) T h Ih) as D.
  destruct h as [c d|x y|c d|c d|]; cbn [In sequence_fact_holds sequence_fact_typed] in Ie, H, D;
    try contradiction.
  - destruct Ie as [<-|[]]. exact H.
  - destruct (index_linked (sequence_sizes hs) c d) eqn:J; [|destruct Ie].
    destruct Ie as [<-|[]]. exact (collection_sequence_guarded _ _ (N c d D J) H).
  - destruct (index_linked (sequence_sizes hs) c d) eqn:J; [|destruct Ie].
    destruct Ie as [<-|[]]. destruct H as [x [y [X [Y E]]]].
    exact (collection_sequence _ _ x y (N c d D J) X Y E).
Qed.

(* The reads below both sizes say nothing about a longer sequence: the empty
   sequence agrees with every sequence there. *)
Theorem guarded_reads_need_sizes : forall (V : Type) (v : V),
    sequence_fact_holds 2 (fun k => match k with 0 => [] | _ => [v] end) (fun _ => 0) (SequenceBelow 0 1) /\
    @nil V <> [v] /\ sequence_check 2 [SequenceBelow 0 1] 0 1 = false.
Proof.
  intros V v. split; [|split; [discriminate | reflexivity]].
  intros i [H _]. exfalso. simpl in H. lia.
Qed.

(* SCHEMA-089, SCHEMA-091 (RFC 0066). The two terminal edges
   that the reader closes itself: structural induction over a chain
   inductive type or @N, and a universal premise in force instantiated at
   written terms. The statements below are the ones the two edges rest on. *)
Section TerminalStatements.
  Context {G D : Type}.

  Theorem chain_induction : forall (H P : G -> nat -> Prop),
      (forall g, H g 0 -> P g 0) ->
      (forall g k, (H g k -> P g k) -> H g (S k) -> P g (S k)) ->
      forall g x, H g x -> P g x.
  Proof.
    intros H P B S' g x. induction x as [|k IH]; [apply B|apply S'; exact IH].
  Qed.

  Theorem induction_edge : forall (B : G -> Prop) (Q : G -> nat -> Prop),
      (forall g, B g -> Q g 0) ->
      (forall g, B g -> forall k, Q g k -> Q g (S k)) ->
      forall g, B g -> forall x, Q g x.
  Proof.
    intros B Q base step g b x. induction x as [|k IH]; [exact (base g b)|exact (step g b k IH)].
  Qed.

  Theorem induction_substitution : forall (H P : G -> nat -> Prop) (s : D -> G) (v : D -> nat),
      (forall g x, H g x -> P g x) -> forall d, H (s d) (v d) -> P (s d) (v d).
  Proof. intros H P s v ind d. exact (ind (s d) (v d)). Qed.

  Theorem premise_instance : forall (A : Type) (H : G -> Prop) (Q : G -> A -> Prop) (t : G -> A),
      (forall g, H g -> forall x, Q g x) -> forall g, H g -> Q g (t g).
  Proof. intros A H Q t all g h. exact (all g h (t g)). Qed.
End TerminalStatements.

(* The executable checks. A term or proposition is read with absolute
   slots, as the reader writes it: the binder of `all` in a context of `c`
   slots is slot `c`, so a substitution treats every slot alike at any
   depth. Every node other than a slot is an operation or an atom with a
   code; the decoder gives equal subtrees without slots equal codes. *)
Inductive sterm : Type :=
  | SVar (k : nat)
  | SOp (code : nat) (kids : list sterm).

Inductive sform : Type :=
  | STop
  | SBot
  | SAnd (a b : sform)
  | SOr (a b : sform)
  | SImp (a b : sform)
  | SIff (a b : sform)
  | SAll (ty : nat) (body : sform)
  | SSome (ty : nat) (body : sform)
  | SAtom (code : nat) (kids : list sterm).

Fixpoint sterm_induction (P : sterm -> Prop) (HV : forall k, P (SVar k))
    (HO : forall c xs, Forall P xs -> P (SOp c xs)) (t : sterm) {struct t} : P t :=
  match t with
  | SVar k => HV k
  | SOp c xs => HO c xs ((fix go (l : list sterm) : Forall P l :=
      match l with
      | [] => Forall_nil P
      | x :: r => Forall_cons x (sterm_induction P HV HO x) (go r)
      end) xs)
  end.

Fixpoint sterm_eqb (s t : sterm) {struct s} : bool :=
  match s, t with
  | SVar i, SVar j => Nat.eqb i j
  | SOp c xs, SOp d ys =>
      Nat.eqb c d &&
      (fix go (xs ys : list sterm) {struct xs} : bool :=
         match xs, ys with
         | [], [] => true
         | x :: xs', y :: ys' => sterm_eqb x y && go xs' ys'
         | _, _ => false
         end) xs ys
  | _, _ => false
  end.

Lemma sterm_eqb_eq : forall s t, sterm_eqb s t = true -> s = t.
Proof.
  induction s as [k|c xs IH] using sterm_induction; intros [j|d ys] E; cbn in E; try discriminate.
  - apply Nat.eqb_eq in E. now subst.
  - apply andb_true_iff in E as [E1 E2]. apply Nat.eqb_eq in E1. subst d. f_equal.
    revert ys E2. induction IH as [|x xs' Hx _ IHl]; intros [|y ys] E2; try discriminate; [reflexivity|].
    apply andb_true_iff in E2 as [E3 E4]. f_equal; [now apply Hx|now apply IHl].
Qed.

Fixpoint sterms_eqb (xs ys : list sterm) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => sterm_eqb x y && sterms_eqb xs' ys'
  | _, _ => false
  end.

Lemma sterms_eqb_eq : forall xs ys, sterms_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] E; cbn in E; try discriminate; [reflexivity|].
  apply andb_true_iff in E as [E1 E2]. f_equal; [now apply sterm_eqb_eq|now apply IH].
Qed.

Fixpoint sform_eqb (p q : sform) : bool :=
  match p, q with
  | STop, STop | SBot, SBot => true
  | SAnd a b, SAnd c d | SOr a b, SOr c d | SImp a b, SImp c d | SIff a b, SIff c d =>
      sform_eqb a c && sform_eqb b d
  | SAll s a, SAll t b | SSome s a, SSome t b => Nat.eqb s t && sform_eqb a b
  | SAtom c xs, SAtom d ys => Nat.eqb c d && sterms_eqb xs ys
  | _, _ => false
  end.

Lemma sform_eqb_eq : forall p q, sform_eqb p q = true -> p = q.
Proof.
  induction p; intros [] E; cbn in E; try discriminate; try reflexivity;
    repeat rewrite andb_true_iff in E; try destruct E as [E1 E2];
    try (apply Nat.eqb_eq in E1; subst);
    f_equal; auto using sterms_eqb_eq.
Qed.

Definition smember (p : sform) (hs : list sform) : bool := existsb (sform_eqb p) hs.

Lemma smember_in : forall p hs, smember p hs = true -> In p hs.
Proof.
  intros p hs M. apply existsb_exists in M as [q [I E]]. apply sform_eqb_eq in E. now subst.
Qed.

Fixpoint tsub (f : nat -> sterm) (t : sterm) : sterm :=
  match t with
  | SVar k => f k
  | SOp c xs => SOp c (map (tsub f) xs)
  end.

Fixpoint fsub (f : nat -> sterm) (p : sform) : sform :=
  match p with
  | STop => STop
  | SBot => SBot
  | SAnd a b => SAnd (fsub f a) (fsub f b)
  | SOr a b => SOr (fsub f a) (fsub f b)
  | SImp a b => SImp (fsub f a) (fsub f b)
  | SIff a b => SIff (fsub f a) (fsub f b)
  | SAll T b => SAll T (fsub f b)
  | SSome T b => SSome T (fsub f b)
  | SAtom c xs => SAtom c (map (tsub f) xs)
  end.

Fixpoint tbelow (n : nat) (t : sterm) : bool :=
  match t with
  | SVar k => k <? n
  | SOp _ xs => forallb (tbelow n) xs
  end.

Lemma tbelow_weaken : forall n m t, n <= m -> tbelow n t = true -> tbelow m t = true.
Proof.
  intros n m t L. induction t as [k|c xs IH] using sterm_induction; cbn; intro B.
  - apply Nat.ltb_lt in B. apply Nat.ltb_lt. lia.
  - rewrite forallb_forall in B |- *. rewrite Forall_forall in IH. intros x I. exact (IH x I (B x I)).
Qed.

(* `rebase(Q, c, c, &t)`: slot `c` reads as `t`, every later slot moves
   down by one. *)
Definition slot_inst (c : nat) (t : sterm) (k : nat) : sterm :=
  if k <? c then SVar k else if k =? c then t else SVar (k - 1).
(* `rebase(Q, c, c + 1, &u)`: slot `c` reads as `u`, no other slot moves. *)
Definition slot_retarget (c : nat) (u : sterm) (k : nat) : sterm :=
  if k =? c then u else SVar k.
(* `rebase(P, c, c + 1)` of a premise when a binder is introduced at `c`. *)
Definition slot_lift (c : nat) (k : nat) : sterm :=
  if k <? c then SVar k else SVar (S k).
(* A successor written over slot 0, read over slot `c`. *)
Definition slot_fill (c : nat) (k : nat) : sterm :=
  if k =? 0 then SVar c else SVar (k + c).

(* The typing of the written terms: a slot has the type of its value
   binder, an operation the result its signature gives for the types of
   its arguments. *)
Definition signature := list (nat * (list nat * nat)).

Fixpoint ttype (ctx : list (option nat)) (sig : signature) (t : sterm) : option nat :=
  match t with
  | SVar k => match nth_error ctx k with Some (Some T) => Some T | _ => None end
  | SOp c xs =>
      match find (fun e => Nat.eqb (fst e) c) sig with
      | Some (_, (args, r)) =>
          if (fix go (args : list nat) (xs : list sterm) {struct xs} : bool :=
                match args, xs with
                | [], [] => true
                | a :: args', x :: xs' =>
                    match ttype ctx sig x with
                    | Some b => Nat.eqb a b && go args' xs'
                    | None => false
                    end
                | _, _ => false
                end) args xs
          then Some r else None
      | None => None
      end
  end.

Definition induction_check (c : nat) (hs : list sform) (T : nat) (zero step : sterm) (g : sform) : bool :=
  match g with
  | SAll T' q =>
      let next := tsub (slot_fill c) step in
      Nat.eqb T T' && tbelow 0 zero && tbelow 1 step && tbelow (S c) next &&
      smember (fsub (slot_inst c zero) q) hs &&
      smember (SAll T (SImp q (fsub (slot_retarget c next) q))) hs
  | _ => false
  end.

Fixpoint instantiate_terms (ctx : list (option nat)) (sig : signature) (f : sform) (ts : list sterm) : option sform :=
  match ts with
  | [] => Some f
  | t :: rest =>
      match f with
      | SAll T body =>
          match ttype ctx sig t with
          | Some T' =>
              if Nat.eqb T T' && tbelow (List.length ctx) t
              then instantiate_terms ctx sig (fsub (slot_inst (List.length ctx) t) body) rest else None
          | None => None
          end
      | _ => None
      end
  end.

Definition instance_check (ctx : list (option nat)) (sig : signature) (hs : list sform) (i : nat)
    (ts : list sterm) (g : sform) : bool :=
  (0 <? List.length ts) && (List.length ts <=? 64) &&
  match nth_error hs i with
  | Some f => match instantiate_terms ctx sig f ts with Some h => sform_eqb h g | None => false end
  | None => false
  end.

(* The steps before the edge (SCHEMA-071, SCHEMA-072): an introduction
   opens the goal's binder or antecedent; a lemma adds the conclusion of
   an earlier claim stated over exactly this context and these premises. *)
Inductive sstep : Type :=
  | StepIntro
  | StepLemma (ctx : list (option nat)) (hs : list sform) (p : sform).

Fixpoint codes_eqb (xs ys : list (option nat)) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' =>
      match x, y with
      | Some a, Some b => Nat.eqb a b
      | None, None => true
      | _, _ => false
      end && codes_eqb xs' ys'
  | _, _ => false
  end.

Lemma codes_eqb_eq : forall xs ys, codes_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] E; cbn in E; try discriminate; [reflexivity|].
  apply andb_true_iff in E as [E1 E2]. f_equal; [|now apply IH].
  destruct x, y; try discriminate; [now apply Nat.eqb_eq in E1; subst|reflexivity].
Qed.

Fixpoint forms_eqb (xs ys : list sform) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => sform_eqb x y && forms_eqb xs' ys'
  | _, _ => false
  end.

Lemma forms_eqb_eq : forall xs ys, forms_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] E; cbn in E; try discriminate; [reflexivity|].
  apply andb_true_iff in E as [E1 E2]. f_equal; [now apply sform_eqb_eq|now apply IH].
Qed.

Fixpoint steps_run (ctx : list (option nat)) (hs : list sform) (g : sform) (steps : list sstep)
    : option (list (option nat) * list sform * sform) :=
  match steps with
  | [] => Some (ctx, hs, g)
  | StepIntro :: rest =>
      match g with
      | SAll T b => steps_run (ctx ++ [Some T]) (map (fsub (slot_lift (List.length ctx))) hs) b rest
      | SImp a b => steps_run ctx (hs ++ [a]) b rest
      | _ => None
      end
  | StepLemma lctx lhs p :: rest =>
      if codes_eqb lctx ctx && forms_eqb lhs hs then steps_run ctx (hs ++ [p]) g rest else None
  end.

Inductive sedge : Type :=
  | EdgeInduction (T : nat) (zero step : sterm)
  | EdgeInstance (sig : signature) (i : nat) (ts : list sterm).

Definition terminal_check (ctx : list (option nat)) (hs : list sform) (g : sform) (steps : list sstep)
    (edge : sedge) : bool :=
  match steps_run ctx hs g steps with
  | Some (ctx', hs', g') =>
      match edge with
      | EdgeInduction T zero step => induction_check (List.length ctx') hs' T zero step g'
      | EdgeInstance sig i ts => instance_check ctx' sig hs' i ts g'
      end
  | None => false
  end.

Section TerminalSemantics.
  Variables (V : Type) (default : V) (op : nat -> list V -> V)
    (atom : nat -> list V -> Prop) (has_type : nat -> V -> Prop).

  Fixpoint sden (rho : list V) (t : sterm) : V :=
    match t with
    | SVar k => nth k rho default
    | SOp c xs => op c (map (sden rho) xs)
    end.

  Fixpoint sholds (rho : list V) (p : sform) : Prop :=
    match p with
    | STop => True
    | SBot => False
    | SAnd a b => sholds rho a /\ sholds rho b
    | SOr a b => sholds rho a \/ sholds rho b
    | SImp a b => sholds rho a -> sholds rho b
    | SIff a b => (sholds rho a <-> sholds rho b)
    | SAll T b => forall v, has_type T v -> sholds (rho ++ [v]) b
    | SSome T b => exists v, has_type T v /\ sholds (rho ++ [v]) b
    | SAtom c xs => atom c (map (sden rho) xs)
    end.

  (* A substitution is read in a shorter or longer environment: the slots
     below `List.length r2` read as `r2` does, every later slot keeps its
     distance to the end. *)
  Lemma tsub_den : forall f r1 r2 tau t,
      (forall k tau', k < List.length r2 -> sden (r1 ++ tau') (f k) = nth k r2 default) ->
      (forall k, List.length r2 <= k -> f k = SVar (k - List.length r2 + List.length r1)) ->
      sden (r1 ++ tau) (tsub f t) = sden (r2 ++ tau) t.
  Proof.
    intros f r1 r2 tau t H1 H2. induction t as [k|c xs IH] using sterm_induction; cbn.
    - destruct (Nat.lt_ge_cases k (List.length r2)) as [L|L].
      + rewrite H1 by exact L. now rewrite app_nth1 by exact L.
      + rewrite H2 by exact L. cbn. rewrite app_nth2 by lia. rewrite app_nth2 by exact L.
        f_equal. lia.
    - f_equal. rewrite map_map. apply map_ext_Forall. exact IH.
  Qed.

  Lemma fsub_holds : forall p f r1 r2 tau,
      (forall k tau', k < List.length r2 -> sden (r1 ++ tau') (f k) = nth k r2 default) ->
      (forall k, List.length r2 <= k -> f k = SVar (k - List.length r2 + List.length r1)) ->
      (sholds (r1 ++ tau) (fsub f p) <-> sholds (r2 ++ tau) p).
  Proof.
    induction p as [| |a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa b IHb|T b IHb|T b IHb|c xs];
      intros f r1 r2 tau H1 H2; cbn.
    - tauto.
    - tauto.
    - rewrite (IHa f r1 r2 tau H1 H2), (IHb f r1 r2 tau H1 H2). tauto.
    - rewrite (IHa f r1 r2 tau H1 H2), (IHb f r1 r2 tau H1 H2). tauto.
    - rewrite (IHa f r1 r2 tau H1 H2), (IHb f r1 r2 tau H1 H2). tauto.
    - rewrite (IHa f r1 r2 tau H1 H2), (IHb f r1 r2 tau H1 H2). tauto.
    - split; intros A v Hv; specialize (A v Hv); rewrite <- app_assoc in A |- *;
        apply (IHb f r1 r2 (tau ++ [v]) H1 H2); exact A.
    - split; intros [v [Hv A]]; exists v; split; try exact Hv; rewrite <- app_assoc in A |- *;
        apply (IHb f r1 r2 (tau ++ [v]) H1 H2); exact A.
    - rewrite map_map, (map_ext _ _ (fun x => tsub_den f r1 r2 tau x H1 H2)). reflexivity.
  Qed.

  Lemma tbelow_den : forall rho tau t, tbelow (List.length rho) t = true -> sden (rho ++ tau) t = sden rho t.
  Proof.
    intros rho tau t. induction t as [k|c xs IH] using sterm_induction; cbn; intro B.
    - apply Nat.ltb_lt in B. now apply app_nth1.
    - f_equal. apply map_ext_in. intros x I. rewrite forallb_forall in B.
      rewrite Forall_forall in IH. exact (IH x I (B x I)).
  Qed.

  Lemma slot_inst_holds : forall p t rho tau, tbelow (List.length rho) t = true ->
      (sholds (rho ++ tau) (fsub (slot_inst (List.length rho) t) p) <->
       sholds ((rho ++ [sden rho t]) ++ tau) p).
  Proof.
    intros p t rho tau B. apply fsub_holds.
    - intros k tau' L. rewrite !length_app in L; cbn in L. unfold slot_inst.
      destruct (Nat.ltb_spec k (List.length rho)).
      + cbn. rewrite !app_nth1 by (rewrite ?length_app; cbn; lia). reflexivity.
      + destruct (Nat.eqb_spec k (List.length rho)); [|lia]. subst k.
        rewrite (tbelow_den rho tau' t B). rewrite app_nth2 by lia. now rewrite Nat.sub_diag.
    - intros k L. rewrite !length_app in L |- *; cbn in L |- *. unfold slot_inst.
      destruct (Nat.ltb_spec k (List.length rho)); [lia|].
      destruct (Nat.eqb_spec k (List.length rho)); [lia|]. f_equal. lia.
  Qed.

  Lemma slot_retarget_holds : forall p u rho v tau, tbelow (S (List.length rho)) u = true ->
      (sholds ((rho ++ [v]) ++ tau) (fsub (slot_retarget (List.length rho) u) p) <->
       sholds ((rho ++ [sden (rho ++ [v]) u]) ++ tau) p).
  Proof.
    intros p u rho v tau B. apply fsub_holds.
    - intros k tau' L. rewrite !length_app in L; cbn in L. unfold slot_retarget.
      destruct (Nat.eqb_spec k (List.length rho)).
      + subst k. rewrite (tbelow_den (rho ++ [v]) tau' u) by (rewrite !length_app; cbn; now rewrite Nat.add_1_r).
        rewrite app_nth2 by lia. now rewrite Nat.sub_diag.
      + cbn. rewrite !app_nth1 by (rewrite ?length_app; cbn; lia). reflexivity.
    - intros k L. rewrite !length_app in L |- *; cbn in L |- *. unfold slot_retarget.
      destruct (Nat.eqb_spec k (List.length rho)); [lia|]. f_equal. rewrite ?length_app in *. cbn [List.length] in *. lia.
  Qed.

  Lemma slot_lift_holds : forall p rho v tau,
      (sholds ((rho ++ [v]) ++ tau) (fsub (slot_lift (List.length rho)) p) <-> sholds (rho ++ tau) p).
  Proof.
    intros p rho v tau. apply fsub_holds.
    - intros k tau' L. unfold slot_lift. destruct (Nat.ltb_spec k (List.length rho)); [|lia].
      cbn. rewrite !app_nth1 by (rewrite ?length_app; cbn; lia). reflexivity.
    - intros k L. unfold slot_lift. destruct (Nat.ltb_spec k (List.length rho)); [lia|].
      rewrite !length_app; cbn. f_equal. lia.
  Qed.

  Lemma slot_fill_den : forall step rho w,
      sden (rho ++ [w]) (tsub (slot_fill (List.length rho)) step) = sden [w] step.
  Proof.
    intros step rho w.
    assert (D := tsub_den (slot_fill (List.length rho)) (rho ++ [w]) [w] [] step).
    rewrite !app_nil_r in D. apply D.
    - intros k tau' L. cbn in L. assert (k = 0) by lia. subst k. unfold slot_fill. cbn.
      rewrite app_nth1 by (rewrite !length_app; cbn; lia).
      rewrite app_nth2 by lia. now rewrite Nat.sub_diag.
    - intros k L. cbn in L. unfold slot_fill. destruct (Nat.eqb_spec k 0); [lia|].
      rewrite !length_app; cbn. f_equal. lia.
  Qed.

  Lemma iter_typed : forall T zero step n, has_type T (sden [] zero) ->
      (forall v, has_type T v -> has_type T (sden [v] step)) ->
      has_type T (Nat.iter n (fun w => sden [w] step) (sden [] zero)).
  Proof.
    intros T zero step n Z Sx. induction n as [|n IH]; [exact Z|].
    rewrite Nat.iter_succ. apply Sx. exact IH.
  Qed.

  (* `T` is generated by its constant and its successor, as `nat` is: the
     chain inductive types and @N. *)
  Definition chain_type (T : nat) (zero step : sterm) : Prop :=
    has_type T (sden [] zero) /\
    (forall v, has_type T v -> has_type T (sden [v] step)) /\
    (forall v, has_type T v -> exists n, v = Nat.iter n (fun w => sden [w] step) (sden [] zero)).

  Theorem induction_check_sound : forall rho hs T zero step g,
      induction_check (List.length rho) hs T zero step g = true ->
      chain_type T zero step -> Forall (sholds rho) hs -> sholds rho g.
  Proof.
    intros rho hs T zero step g C [Z [Sx Gen]] F.
    destruct g as [| | | | | |T' q| |]; try discriminate. unfold induction_check in C. cbv zeta in C.
    repeat rewrite andb_true_iff in C.
    destruct C as [[[[[E Bz] Bs] Bn] Mb] Ms]. apply Nat.eqb_eq in E. subst T'.
    apply smember_in in Mb, Ms.
    pose proof (proj1 (Forall_forall _ _) F _ Mb) as Base.
    pose proof (proj1 (Forall_forall _ _) F _ Ms) as Step. cbn [sholds] in Step.
    pose proof (tbelow_den [] rho zero Bz) as Dz. cbn in Dz.
    pose proof (proj1 (slot_inst_holds q zero rho [] (tbelow_weaken 0 _ zero (Nat.le_0_l _) Bz))) as Hb.
    rewrite !app_nil_r, Dz in Hb. specialize (Hb Base).
    intros v Hv. destruct (Gen v Hv) as [n ->]. clear Hv.
    induction n as [|n IH].
    - exact Hb.
    - pose proof (iter_typed T zero step n Z Sx) as Tn.
      set (w := Nat.iter n (fun w => sden [w] step) (sden [] zero)) in *.
      pose proof (Step w Tn IH) as Sn.
      pose proof (proj1 (slot_retarget_holds q _ rho w [] Bn)) as Hs.
      rewrite !app_nil_r, slot_fill_den in Hs. specialize (Hs Sn).
      rewrite Nat.iter_succ. exact Hs.
  Qed.

  Definition env_typed (ctx : list (option nat)) (rho : list V) : Prop :=
    forall k T, nth_error ctx k = Some (Some T) -> has_type T (nth k rho default).

  Definition sig_sound (sig : signature) : Prop :=
    forall c args r, In (c, (args, r)) sig -> forall vs, Forall2 has_type args vs -> has_type r (op c vs).

  Lemma ttype_sound : forall ctx sig rho, env_typed ctx rho -> sig_sound sig ->
      forall t T, ttype ctx sig t = Some T -> has_type T (sden rho t).
  Proof.
    intros ctx sig rho E Sg t. induction t as [k|c xs IH] using sterm_induction; intros T Y; cbn in Y |- *.
    - destruct (nth_error ctx k) as [[U|]|] eqn:N; try discriminate. injection Y as <-. exact (E k U N).
    - destruct (find (fun e => Nat.eqb (fst e) c) sig) as [[c' [args r]]|] eqn:Fd; [|discriminate].
      apply find_some in Fd as [I Ec]. cbn in Ec. apply Nat.eqb_eq in Ec. subst c'.
      match type of Y with (if ?b then _ else _) = _ => destruct b eqn:Gs; [|discriminate] end.
      injection Y as <-. apply (Sg c args r I).
      clear I. revert args Gs. induction IH as [|x xs' Hx _ IHl]; intros [|a args] Gs; cbn in Gs |- *;
        try discriminate; [constructor|].
      destruct (ttype ctx sig x) as [b|] eqn:Tx; [|discriminate].
      apply andb_true_iff in Gs as [Ea Gs]. apply Nat.eqb_eq in Ea. subst b.
      constructor; [exact (Hx a eq_refl)|exact (IHl args Gs)].
  Qed.

  Lemma instantiate_terms_sound : forall ctx sig rho ts f h, List.length rho = List.length ctx ->
      env_typed ctx rho -> sig_sound sig -> instantiate_terms ctx sig f ts = Some h ->
      sholds rho f -> sholds rho h.
  Proof.
    intros ctx sig rho ts. induction ts as [|t ts IH]; intros f h L E Sg I Hf; cbn in I.
    - now injection I as <-.
    - destruct f as [| | | | | |T body| |]; try discriminate.
      destruct (ttype ctx sig t) as [T'|] eqn:Y; [|discriminate].
      destruct (Nat.eqb T T' && tbelow (List.length ctx) t) eqn:B; [|discriminate].
      apply andb_true_iff in B as [ET Bt]. apply Nat.eqb_eq in ET. subst T'.
      apply (IH _ h L E Sg I). rewrite <- L in Bt |- *.
      pose proof (proj2 (slot_inst_holds body t rho [] Bt)) as Hi. rewrite !app_nil_r in Hi.
      apply Hi. exact (Hf _ (ttype_sound ctx sig rho E Sg t T Y)).
  Qed.

  Theorem instance_check_sound : forall ctx sig hs i ts g rho,
      instance_check ctx sig hs i ts g = true -> List.length rho = List.length ctx ->
      env_typed ctx rho -> sig_sound sig -> Forall (sholds rho) hs -> sholds rho g.
  Proof.
    intros ctx sig hs i ts g rho C L E Sg F. unfold instance_check in C.
    repeat rewrite andb_true_iff in C. destruct C as [_ C].
    destruct (nth_error hs i) as [f|] eqn:N; [|discriminate].
    destruct (instantiate_terms ctx sig f ts) as [h|] eqn:I; [|discriminate].
    apply sform_eqb_eq in C. subst h.
    apply (instantiate_terms_sound ctx sig rho ts f g L E Sg I).
    exact (proj1 (Forall_forall _ _) F _ (nth_error_In _ _ N)).
  Qed.

  Definition step_sound (s : sstep) : Prop :=
    match s with
    | StepIntro => True
    | StepLemma lctx lhs p =>
        forall rho, List.length rho = List.length lctx -> env_typed lctx rho -> Forall (sholds rho) lhs -> sholds rho p
    end.

  Lemma env_typed_extend : forall ctx rho T v, List.length rho = List.length ctx -> env_typed ctx rho ->
      has_type T v -> env_typed (ctx ++ [Some T]) (rho ++ [v]).
  Proof.
    intros ctx rho T v L E Hv k U N. destruct (Nat.lt_ge_cases k (List.length ctx)) as [K|K].
    - rewrite nth_error_app1 in N by exact K. rewrite app_nth1 by lia. exact (E k U N).
    - rewrite nth_error_app2 in N by exact K. destruct (k - List.length ctx) as [|j] eqn:J.
      + cbn in N. injection N as <-. rewrite app_nth2 by lia. now replace (k - List.length rho) with 0 by lia.
      + destruct j; discriminate.
  Qed.

  Lemma steps_run_sound : forall steps ctx hs g ctx' hs' g', steps_run ctx hs g steps = Some (ctx', hs', g') ->
      Forall step_sound steps ->
      (forall rho', List.length rho' = List.length ctx' -> env_typed ctx' rho' -> Forall (sholds rho') hs' ->
         sholds rho' g') ->
      forall rho, List.length rho = List.length ctx -> env_typed ctx rho -> Forall (sholds rho) hs -> sholds rho g.
  Proof.
    induction steps as [|s steps IH]; intros ctx hs g ctx' hs' g' R Ss Final rho L E F; cbn in R.
    - injection R as <- <- <-. exact (Final rho L E F).
    - inversion Ss as [|s' steps' Hs Ss']; subst. destruct s as [|lctx lhs p].
      + destruct g as [| | | |a b| |T b| |]; try discriminate.
        * cbn. intro A. apply (IH ctx (hs ++ [a]) b ctx' hs' g' R Ss' Final rho L E).
          apply Forall_app. split; [exact F|constructor; [exact A|constructor]].
        * cbn. intros v Hv. apply (IH _ _ b ctx' hs' g' R Ss' Final).
          -- rewrite !length_app. cbn. lia.
          -- exact (env_typed_extend ctx rho T v L E Hv).
          -- apply Forall_map. apply Forall_forall. intros h I.
             pose proof (proj2 (slot_lift_holds h rho v [])) as Hl. rewrite !app_nil_r in Hl.
             rewrite <- L. apply Hl. exact (proj1 (Forall_forall _ _) F h I).
      + destruct (codes_eqb lctx ctx && forms_eqb lhs hs) eqn:C; [|discriminate].
        apply andb_true_iff in C as [C1 C2]. apply codes_eqb_eq in C1. apply forms_eqb_eq in C2.
        subst lctx lhs. apply (IH ctx (hs ++ [p]) g ctx' hs' g' R Ss' Final rho L E).
        apply Forall_app. split; [exact F|constructor; [exact (Hs rho L E F)|constructor]].
  Qed.

  Definition edge_sound (e : sedge) : Prop :=
    match e with
    | EdgeInduction T zero step => chain_type T zero step
    | EdgeInstance sig _ _ => sig_sound sig
    end.

  Theorem terminal_check_sound : forall ctx hs g steps edge,
      terminal_check ctx hs g steps edge = true -> Forall step_sound steps -> edge_sound edge ->
      forall rho, List.length rho = List.length ctx -> env_typed ctx rho -> Forall (sholds rho) hs -> sholds rho g.
  Proof.
    intros ctx hs g steps edge C Ss Es. unfold terminal_check in C.
    destruct (steps_run ctx hs g steps) as [[[ctx' hs'] g']|] eqn:R; [|discriminate].
    apply (steps_run_sound steps ctx hs g ctx' hs' g' R Ss).
    intros rho' L' E' F'. destruct edge as [T zero step|sig i ts]; cbn in Es.
    - rewrite <- L' in C. exact (induction_check_sound rho' hs' T zero step g' C Es F').
    - exact (instance_check_sound ctx' sig hs' i ts g' rho' C L' E' Es F').
  Qed.
End TerminalSemantics.

(* SCHEMA-086 to SCHEMA-088 (RFC 0064). Quotients of typed Law units,
   decided again over the syntax of the terminal edges. A quotient has the
   code of its type, of its carrier and of the equality at it, and its
   relation over the slots 0 and 1. A lift has its code, the types of its
   parameters and its result type (none for a proposition). A claim is an
   earlier typed Law: its context, its premises and its conclusion. *)
Inductive qdecl : Type := QuotientDecl (ty carrier eqc : nat) (rel : sform).
Inductive ldecl : Type := LiftDecl (code : nat) (params : list nat) (result : option nat).

Definition qfind (qs : list qdecl) (T : nat) : option qdecl :=
  find (fun q => match q with QuotientDecl t _ _ _ => Nat.eqb t T end) qs.
Definition qeq_of (qs : list qdecl) (c : nat) : option qdecl :=
  find (fun q => match q with QuotientDecl _ _ e _ => Nat.eqb e c end) qs.
Definition lfind (ls : list ldecl) (c : nat) : option ldecl :=
  find (fun l => match l with LiftDecl f _ _ => Nat.eqb f c end) ls.
Definition is_quot (qs : list qdecl) (T : nat) : bool :=
  match qfind qs T with Some _ => true | None => false end.

Definition qslot qs (ctx : list nat) (k : nat) : option nat :=
  match nth_error ctx k with Some T => if is_quot qs T then Some T else None | None => None end.

Definition qkind qs ls ctx (t : sterm) : option nat :=
  match t with
  | SVar k => qslot qs ctx k
  | SOp c _ =>
      match lfind ls c with
      | Some (LiftDecl _ _ (Some r)) => if is_quot qs r then Some r else None
      | _ => None
      end
  end.

Definition plain qs ls ctx (t : sterm) : bool :=
  match qkind qs ls ctx t with None => true | Some _ => false end.

Definition qarg qs ls ctx (p : nat) (x : sterm) : bool :=
  match qkind qs ls ctx x with
  | Some T => Nat.eqb T p
  | None =>
      negb (is_quot qs p) &&
      match x with
      | SVar k => match nth_error ctx k with Some T => Nat.eqb T p | None => false end
      | SOp _ _ => false
      end
  end.

Fixpoint qargs qs ls ctx (ps : list nat) (xs : list sterm) : bool :=
  match ps, xs with
  | [], [] => true
  | p :: ps', x :: xs' => qarg qs ls ctx p x && qargs qs ls ctx ps' xs'
  | _, _ => false
  end.

Fixpoint qterm qs ls ctx (t : sterm) : bool :=
  match t with
  | SVar _ => true
  | SOp c xs =>
      match lfind ls c with
      | Some (LiftDecl _ ps (Some _)) => qargs qs ls ctx ps xs
      | Some (LiftDecl _ _ None) => false
      | None => forallb (plain qs ls ctx) xs
      end &&
      (fix go (xs : list sterm) : bool :=
         match xs with [] => true | x :: r => qterm qs ls ctx x && go r end) xs
  end.

Fixpoint qform qs ls (ctx : list nat) (p : sform) : bool :=
  match p with
  | STop | SBot => true
  | SAnd a b | SOr a b | SImp a b | SIff a b => qform qs ls ctx a && qform qs ls ctx b
  | SAll T b | SSome T b => qform qs ls (ctx ++ [T]) b
  | SAtom c xs =>
      forallb (qterm qs ls ctx) xs &&
      match qeq_of qs c with
      | Some (QuotientDecl T _ _ _) =>
          match xs with
          | [a; b] =>
              match qkind qs ls ctx a, qkind qs ls ctx b with
              | Some A, Some B => Nat.eqb A T && Nat.eqb B T
              | _, _ => false
              end
          | _ => false
          end
      | None =>
          match lfind ls c with
          | Some (LiftDecl _ ps None) => qargs qs ls ctx ps xs
          | Some (LiftDecl _ _ (Some _)) => false
          | None => forallb (plain qs ls ctx) xs
          end
      end
  end.

Fixpoint fquot_free qs (p : sform) : bool :=
  match p with
  | STop | SBot | SAtom _ _ => true
  | SAnd a b | SOr a b | SImp a b | SIff a b => fquot_free qs a && fquot_free qs b
  | SAll T b | SSome T b => negb (is_quot qs T) && fquot_free qs b
  end.

Definition rel_slot (w : nat) (a b : sterm) (k : nat) : sterm :=
  if k =? 0 then a else if k =? 1 then b else SVar (k - 2 + w).
Definition rel_at (R : sform) (w : nat) (a b : sterm) : sform := fsub (rel_slot w a b) R.

Definition claim := (list nat * list sform * sform)%type.

Definition equivalence_claims (q : qdecl) : list claim :=
  match q with
  | QuotientDecl _ C _ R =>
      [([C], [], rel_at R 1 (SVar 0) (SVar 0));
       ([C; C], [rel_at R 2 (SVar 0) (SVar 1)], rel_at R 2 (SVar 1) (SVar 0));
       ([C; C; C], [rel_at R 3 (SVar 0) (SVar 1); rel_at R 3 (SVar 1) (SVar 2)], rel_at R 3 (SVar 0) (SVar 2))]
  end.

Definition eq_code qs (T : nat) : nat :=
  match qfind qs T with Some (QuotientDecl _ _ e _) => e | None => 0 end.

Definition swapped (n j : nat) : list sterm := map (fun k => if k =? j then SVar n else SVar k) (seq 0 n).

Definition independence_claim qs (eqc : nat) (l : ldecl) (j : nat) : claim :=
  match l with
  | LiftDecl f ps r =>
      let n := List.length ps in
      let pj := nth j ps 0 in
      (ps ++ [pj], [SAtom (eq_code qs pj) [SVar j; SVar n]],
       match r with
       | Some t =>
           SAtom (if is_quot qs t then eq_code qs t else eqc) [SOp f (map SVar (seq 0 n)); SOp f (swapped n j)]
       | None => SIff (SAtom f (map SVar (seq 0 n))) (SAtom f (swapped n j))
       end)
  end.

Definition independence_claims qs eqc (l : ldecl) : list claim :=
  match l with
  | LiftDecl _ ps _ =>
      map (independence_claim qs eqc l) (filter (fun j => is_quot qs (nth j ps 0)) (seq 0 (List.length ps)))
  end.

Definition claim_eqb (c d : claim) : bool :=
  let '(x, hs, g) := c in
  let '(y, hs', g') := d in
  (if list_eq_dec Nat.eq_dec x y then true else false) && forms_eqb hs hs' && sform_eqb g g'.
Definition claim_in (c : claim) (claims : list claim) : bool := existsb (claim_eqb c) claims.

Definition qconsistent qs (q : qdecl) : bool :=
  match q with
  | QuotientDecl T _ E _ =>
      match qfind qs T, qeq_of qs E with
      | Some (QuotientDecl _ _ E1 _), Some (QuotientDecl T2 _ _ _) => Nat.eqb E1 E && Nat.eqb T2 T
      | _, _ => false
      end
  end.

Definition quotient_wellformed qs (q : qdecl) : bool :=
  match q with
  | QuotientDecl _ C _ R => negb (is_quot qs C) && qform qs [] [C; C] R && fquot_free qs R && qconsistent qs q
  end.

Definition lift_exempt qs eqc (exemptable : bool) (law : claim) (l : ldecl) : bool :=
  exemptable && claim_in law (independence_claims qs eqc l).

Definition quotient_check qs ls (eqc : nat) (exemptable : bool) (claims : list claim)
    (ctx : list nat) (hs : list sform) (g : sform) : bool :=
  forallb (quotient_wellformed qs) qs &&
  forallb (fun q => forallb (fun c => claim_in c claims) (equivalence_claims q)) qs &&
  forallb (qform qs ls ctx) (g :: hs) &&
  forallb (fun l => lift_exempt qs eqc exemptable (ctx, hs, g) l ||
                    forallb (fun c => claim_in c claims) (independence_claims qs eqc l)) ls.

Section QuotientSemantics.
  Variables (V : Type) (default : V) (op : nat -> list V -> V)
    (atom : nat -> list V -> Prop) (has_type : nat -> V -> Prop).
  Local Abbreviation den := (sden V default op).
  Local Abbreviation holds := (sholds V default op atom has_type).

  Definition qrel (qs : list qdecl) (T : nat) (a b : V) : Prop :=
    match qfind qs T with
    | Some (QuotientDecl _ _ _ R) => holds [a; b] R
    | None => a = b
    end.

  Definition quotient_model qs ls (eqc : nat) : Prop :=
    (forall T q, qfind qs T = Some q ->
       match q with QuotientDecl _ C _ _ => forall v, has_type T v <-> has_type C v end) /\
    (forall c q, qeq_of qs c = Some q ->
       match q with QuotientDecl T _ _ _ => forall a b, atom c [a; b] <-> qrel qs T a b end) /\
    (forall a b, atom eqc [a; b] <-> a = b) /\
    (forall f l, lfind ls f = Some l ->
       match l with
       | LiftDecl _ ps (Some r) => forall vs, Forall2 has_type ps vs -> has_type r (op f vs)
       | LiftDecl _ _ None => True
       end).

  Definition claim_valid (c : claim) : Prop :=
    match c with
    | (x, hs, g) => forall rho, List.length rho = List.length x ->
        env_typed V default has_type (map Some x) rho -> Forall (holds rho) hs -> holds rho g
    end.

  Definition equivalence_on (C : V -> Prop) (R : V -> V -> Prop) : Prop :=
    (forall x, C x -> R x x) /\ (forall x y, C x -> C y -> R x y -> R y x) /\
    (forall x y z, C x -> C y -> C z -> R x y -> R y z -> R x z).

  Lemma rel_at_holds : forall R rho a b,
      tbelow (List.length rho) a = true -> tbelow (List.length rho) b = true ->
      (holds rho (rel_at R (List.length rho) a b) <-> holds [den rho a; den rho b] R).
  Proof.
    intros R rho a b Ba Bb.
    pose proof (fsub_holds V default op atom has_type R (rel_slot (List.length rho) a b)
                  rho [den rho a; den rho b] []) as H.
    rewrite !app_nil_r in H. apply H.
    - intros k tau' L. cbn in L. unfold rel_slot.
      destruct k as [|[|k]]; cbn; [apply tbelow_den; exact Ba|apply tbelow_den; exact Bb|lia].
    - intros k L. cbn in L. unfold rel_slot.
      destruct k as [|[|k]]; [lia|lia|]. cbn. f_equal; lia.
  Qed.

  Lemma claim_in_valid : forall c claims, claim_in c claims = true -> Forall claim_valid claims -> claim_valid c.
  Proof.
    intros c claims I F. apply existsb_exists in I as [d [Id E]].
    destruct c as [[x hs] g], d as [[y hs'] g']. unfold claim_eqb in E.
    destruct (list_eq_dec Nat.eq_dec x y) as [->|]; [|discriminate].
    cbn in E. apply andb_true_iff in E as [E1 E2]. apply forms_eqb_eq in E1. apply sform_eqb_eq in E2. subst.
    exact (proj1 (Forall_forall _ _) F _ Id).
  Qed.

  Lemma typed_list : forall (x : list nat) rho,
      (forall k T, nth_error x k = Some T -> has_type T (nth k rho default)) ->
      env_typed V default has_type (map Some x) rho.
  Proof.
    intros x rho H k T N. rewrite nth_error_map in N.
    destruct (nth_error x k) eqn:E; cbn in N; [|discriminate].
    inversion N; subst. exact (H k T E).
  Qed.

  (* QR2. The three claims of a declaration make its relation an
     equivalence on the carrier. *)
  Lemma quotient_equivalence : forall T C E R claims, Forall claim_valid claims ->
      forallb (fun c => claim_in c claims) (equivalence_claims (QuotientDecl T C E R)) = true ->
      equivalence_on (has_type C) (fun a b => holds [a; b] R).
  Proof.
    intros T C E R claims F A. cbn in A. repeat rewrite andb_true_iff in A.
    destruct A as [Ar [As [At _]]].
    pose proof (claim_in_valid _ _ Ar F) as Vr. pose proof (claim_in_valid _ _ As F) as Vs.
    pose proof (claim_in_valid _ _ At F) as Vt. cbn in Vr, Vs, Vt.
    split; [|split].
    - intros x Cx.
      assert (Ty : env_typed V default has_type (map Some [C]) [x]).
      { apply typed_list. intros [|k] U N; cbn in N; [inversion N; subst; exact Cx|destruct k; discriminate]. }
      exact (proj1 (rel_at_holds R [x] (SVar 0) (SVar 0) eq_refl eq_refl) (Vr [x] eq_refl Ty (Forall_nil _))).
    - intros x y Cx Cy Rxy.
      assert (Ty : env_typed V default has_type (map Some [C; C]) [x; y]).
      { apply typed_list. intros [|[|k]] U N; cbn in N; try (inversion N; subst; assumption).
        destruct k; discriminate. }
      apply (proj1 (rel_at_holds R [x; y] (SVar 1) (SVar 0) eq_refl eq_refl)).
      apply (Vs [x; y] eq_refl Ty). constructor; [|constructor].
      exact (proj2 (rel_at_holds R [x; y] (SVar 0) (SVar 1) eq_refl eq_refl) Rxy).
    - intros x y z Cx Cy Cz Rxy Ryz.
      assert (Ty : env_typed V default has_type (map Some [C; C; C]) [x; y; z]).
      { apply typed_list. intros [|[|[|k]]] U N; cbn in N; try (inversion N; subst; assumption).
        destruct k; discriminate. }
      apply (proj1 (rel_at_holds R [x; y; z] (SVar 0) (SVar 2) eq_refl eq_refl)).
      apply (Vt [x; y; z] eq_refl Ty). constructor; [|constructor; [|constructor]].
      + exact (proj2 (rel_at_holds R [x; y; z] (SVar 0) (SVar 1) eq_refl eq_refl) Rxy).
      + exact (proj2 (rel_at_holds R [x; y; z] (SVar 1) (SVar 2) eq_refl eq_refl) Ryz).
  Qed.

  Definition qequivalences qs : Prop := forall T, equivalence_on (has_type T) (qrel qs T).

  Lemma qfind_in : forall qs T q, qfind qs T = Some q ->
      In q qs /\ match q with QuotientDecl t _ _ _ => t = T end.
  Proof.
    intros qs T q F. apply find_some in F as [I E]. split; [exact I|].
    destruct q. now apply Nat.eqb_eq in E.
  Qed.

  Lemma check_equivalences : forall qs ls eqc claims, quotient_model qs ls eqc -> Forall claim_valid claims ->
      forallb (fun q => forallb (fun c => claim_in c claims) (equivalence_claims q)) qs = true ->
      qequivalences qs.
  Proof.
    intros qs ls eqc claims [Mc _] F A T. unfold qrel.
    destruct (qfind qs T) as [[T' C E R]|] eqn:Q.
    - destruct (qfind_in qs T _ Q) as [I _].
      pose proof (proj1 (forallb_forall _ _) A _ I) as B.
      destruct (quotient_equivalence T' C E R claims F B) as [Rf [Sy Tr]].
      pose proof (Mc T _ Q) as Ty. cbn in Ty.
      split; [|split].
      + intros x X. apply Rf, Ty, X.
      + intros x y X Y. apply Sy; apply Ty; assumption.
      + intros x y z X Y Z. apply Tr; apply Ty; assumption.
    - split; [|split]; intros; congruence.
  Qed.

  Lemma nth_map_seq : forall (f : nat -> V) n k, k < n -> nth k (map f (seq 0 n)) default = f k.
  Proof.
    intros f n k L. rewrite (nth_indep _ default (f 0)) by (rewrite length_map, length_seq; exact L).
    rewrite map_nth, seq_nth by exact L. reflexivity.
  Qed.

  Lemma map_nth_seq_self : forall us : list V, map (fun k => nth k us default) (seq 0 (List.length us)) = us.
  Proof.
    intros us. apply nth_ext with (d := default) (d' := default); [now rewrite length_map, length_seq|].
    intros k L. rewrite length_map, length_seq in L. now rewrite nth_map_seq.
  Qed.

  Lemma forall2_nth : forall ps us, List.length us = List.length ps ->
      (forall k, k < List.length ps -> has_type (nth k ps 0) (nth k us default)) -> Forall2 has_type ps us.
  Proof.
    induction ps as [|p ps IH]; intros [|u us] L H; cbn in L; try discriminate; constructor.
    - exact (H 0 (Nat.lt_0_succ _)).
    - apply IH; [lia|]. intros k K. exact (H (S k) (proj1 (Nat.succ_lt_mono _ _) K)).
  Qed.

  Definition lift_res qs (r : option nat) (f : nat) (vs ws : list V) : Prop :=
    match r with
    | Some t => qrel qs t (op f vs) (op f ws)
    | None => (atom f vs <-> atom f ws)
    end.

  Definition args_related qs (ps : list nat) (vs ws : list V) : Prop :=
    List.length vs = List.length ps /\ List.length ws = List.length ps /\
    forall k, k < List.length ps ->
      has_type (nth k ps 0) (nth k vs default) /\ has_type (nth k ps 0) (nth k ws default) /\
      qrel qs (nth k ps 0) (nth k vs default) (nth k ws default).

  Definition respects qs (l : ldecl) : Prop :=
    match l with LiftDecl f ps r => forall vs ws, args_related qs ps vs ws -> lift_res qs r f vs ws end.

  Lemma eq_code_holds : forall qs ls eqc T, quotient_model qs ls eqc ->
      forallb (quotient_wellformed qs) qs = true -> is_quot qs T = true ->
      forall a b, atom (eq_code qs T) [a; b] <-> qrel qs T a b.
  Proof.
    intros qs ls eqc T [_ [Mo _]] W Q a b. unfold is_quot, eq_code in *.
    destruct (qfind qs T) as [[T1 C1 E1 R1]|] eqn:F; [|discriminate].
    destruct (qfind_in qs T _ F) as [I ->].
    pose proof (proj1 (forallb_forall _ _) W _ I) as Wq. cbn in Wq.
    repeat rewrite andb_true_iff in Wq. destruct Wq as [_ Cq]. unfold qconsistent in Cq.
    rewrite F in Cq. destruct (qeq_of qs E1) as [[T2 C2 E2 R2]|] eqn:G; [|discriminate].
    apply andb_true_iff in Cq as [_ Et]. apply Nat.eqb_eq in Et. subst T2.
    exact (Mo E1 _ G a b).
  Qed.

  Lemma result_holds : forall qs ls eqc t, quotient_model qs ls eqc ->
      forallb (quotient_wellformed qs) qs = true ->
      forall a b, atom (if is_quot qs t then eq_code qs t else eqc) [a; b] <-> qrel qs t a b.
  Proof.
    intros qs ls eqc t M W a b. destruct (is_quot qs t) eqn:Q.
    - exact (eq_code_holds qs ls eqc t M W Q a b).
    - destruct M as [_ [_ [Me _]]]. rewrite Me. unfold qrel, is_quot in *.
      destruct (qfind qs t); [discriminate|tauto].
  Qed.

  Definition replace_at (us : list V) (j : nat) (x : V) : list V :=
    map (fun k => if k =? j then x else nth k us default) (seq 0 (List.length us)).

  (* QR4. One independence claim: the lift respects the relation of one
     quotient parameter. *)
  Lemma independence_one : forall qs ls eqc f ps r j claims, quotient_model qs ls eqc ->
      forallb (quotient_wellformed qs) qs = true -> Forall claim_valid claims ->
      claim_in (independence_claim qs eqc (LiftDecl f ps r) j) claims = true ->
      j < List.length ps -> is_quot qs (nth j ps 0) = true ->
      forall us x, List.length us = List.length ps ->
        (forall k, k < List.length ps -> has_type (nth k ps 0) (nth k us default)) ->
        has_type (nth j ps 0) x -> qrel qs (nth j ps 0) (nth j us default) x ->
        lift_res qs r f us (replace_at us j x).
  Proof.
    intros qs ls eqc f ps r j claims M W F I J Q us x L T Tx Rx.
    pose proof (claim_in_valid _ _ I F) as Vc. cbn in Vc.
    set (n := List.length ps) in *.
    assert (Lr : List.length (us ++ [x]) = List.length (ps ++ [nth j ps 0])) by (rewrite !length_app; cbn; lia).
    assert (Nr : forall k, k < n -> nth k (us ++ [x]) default = nth k us default)
      by (intros k K; apply app_nth1; lia).
    assert (Nx : nth n (us ++ [x]) default = x) by (rewrite app_nth2 by lia; now replace (n - List.length us) with 0 by lia).
    assert (Ty : env_typed V default has_type (map Some (ps ++ [nth j ps 0])) (us ++ [x])).
    { apply typed_list. intros k U N. destruct (Nat.lt_ge_cases k n) as [K|K].
      - rewrite nth_error_app1 in N by exact K. rewrite Nr by exact K.
        rewrite (nth_error_nth' ps 0 K) in N. inversion N; subst. exact (T k K).
      - rewrite nth_error_app2 in N by exact K. fold n in N.
        assert (E : k = n).
        { destruct (Nat.eq_dec k n) as [E|E]; [exact E|].
          replace (k - n) with (S (k - n - 1)) in N by lia. destruct (k - n - 1); cbn in N; discriminate. }
        subst k. rewrite Nat.sub_diag in N. cbn in N. inversion N; subst. rewrite Nx. exact Tx. }
    assert (Pm : holds (us ++ [x]) (SAtom (eq_code qs (nth j ps 0)) [SVar j; SVar n])).
    { cbn. rewrite Nr by exact J. rewrite Nx. apply (eq_code_holds qs ls eqc _ M W Q). exact Rx. }
    specialize (Vc (us ++ [x]) Lr Ty (Forall_cons _ Pm (Forall_nil _))).
    assert (Left : map (sden V default op (us ++ [x])) (map SVar (seq 0 n)) = us).
    { rewrite map_map. transitivity (map (fun k => nth k us default) (seq 0 n)).
      - apply map_ext_in. intros k K. apply in_seq in K. apply Nr. lia.
      - rewrite <- L. apply map_nth_seq_self. }
    assert (Right : map (sden V default op (us ++ [x])) (swapped n j) = replace_at us j x).
    { unfold swapped, replace_at. rewrite map_map, L. apply map_ext_in. intros k K. apply in_seq in K.
      destruct (k =? j); cbn; [exact Nx|apply Nr; lia]. }
    destruct r as [t|]; cbn in Vc |- *.
    - rewrite Left, Right in Vc. exact (proj1 (result_holds qs ls eqc t M W _ _) Vc).
    - rewrite Left, Right in Vc. exact Vc.
  Qed.

  Lemma lift_res_refl : forall qs r f vs, qequivalences qs ->
      (forall t, r = Some t -> has_type t (op f vs)) -> lift_res qs r f vs vs.
  Proof.
    intros qs [t|] f vs Eq T; cbn; [|tauto]. exact (proj1 (Eq t) _ (T t eq_refl)).
  Qed.

  Lemma lift_res_trans : forall qs r f us vs ws, qequivalences qs ->
      (forall t, r = Some t -> has_type t (op f us) /\ has_type t (op f vs) /\ has_type t (op f ws)) ->
      lift_res qs r f us vs -> lift_res qs r f vs ws -> lift_res qs r f us ws.
  Proof.
    intros qs [t|] f us vs ws Eq T A B; cbn in *; [|tauto].
    destruct (T t eq_refl) as [Tu [Tv Tw]]. exact (proj2 (proj2 (Eq t)) _ _ _ Tu Tv Tw A B).
  Qed.

  Definition mix (vs ws : list V) (n i : nat) : list V :=
    map (fun k => if k <? i then nth k ws default else nth k vs default) (seq 0 n).

  (* QR4. The claims of every quotient parameter, changed one at a time,
     give independence in all of them together. *)
  Lemma independence_all : forall qs ls eqc c f ps r claims, quotient_model qs ls eqc ->
      forallb (quotient_wellformed qs) qs = true -> Forall claim_valid claims -> qequivalences qs ->
      lfind ls c = Some (LiftDecl f ps r) ->
      forallb (fun x => claim_in x claims) (independence_claims qs eqc (LiftDecl f ps r)) = true ->
      respects qs (LiftDecl f ps r).
  Proof.
    intros qs ls eqc c f ps r claims M W F Eq Lf A vs ws [Lv [Lw H]].
    destruct (find_some _ _ Lf) as [_ Ec]. apply Nat.eqb_eq in Ec. subst c.
    assert (Typed : forall us, List.length us = List.length ps ->
               (forall k, k < List.length ps -> has_type (nth k ps 0) (nth k us default)) ->
               forall t, r = Some t -> has_type t (op f us)).
    { intros us Lu Tu t ->. destruct M as [_ [_ [_ Ml]]]. pose proof (Ml f _ Lf) as Hl. cbn in Hl.
      apply Hl. apply forall2_nth; assumption. }
    set (n := List.length ps) in *.
    assert (Mlen : forall i, List.length (mix vs ws n i) = n)
      by (intros; unfold mix; now rewrite length_map, length_seq).
    assert (Mnth : forall i k, k < n ->
               nth k (mix vs ws n i) default = if k <? i then nth k ws default else nth k vs default)
      by (intros i k K; unfold mix; now rewrite nth_map_seq).
    assert (Mtyped : forall i k, k < n -> has_type (nth k ps 0) (nth k (mix vs ws n i) default))
      by (intros i k K; rewrite Mnth by exact K; destruct (k <? i); apply H; exact K).
    assert (Rtyped : forall i t, r = Some t -> has_type t (op f (mix vs ws n i)))
      by (intros i; apply Typed; [apply Mlen|apply Mtyped]).
    assert (Vtyped : forall t, r = Some t -> has_type t (op f vs))
      by (apply Typed; [exact Lv|intros k K; apply H; exact K]).
    assert (Chain : forall i, i <= n -> lift_res qs r f vs (mix vs ws n i)).
    { induction i as [|i IH]; intros Li.
      - replace (mix vs ws n 0) with vs; [exact (lift_res_refl qs r f vs Eq Vtyped)|].
        apply nth_ext with (d := default) (d' := default); [rewrite Mlen; exact Lv|].
        intros k K. rewrite Mnth by lia. reflexivity.
      - assert (Step : lift_res qs r f (mix vs ws n i) (mix vs ws n (S i))).
        { destruct (is_quot qs (nth i ps 0)) eqn:Q.
          - replace (mix vs ws n (S i)) with (replace_at (mix vs ws n i) i (nth i ws default)).
            + apply (independence_one qs ls eqc f ps r i claims M W F).
              * unfold independence_claims in A. rewrite forallb_forall in A. apply A.
                apply in_map. apply filter_In. split; [apply in_seq; lia|exact Q].
              * lia.
              * exact Q.
              * apply Mlen.
              * exact (Mtyped i).
              * apply H. lia.
              * rewrite Mnth by lia. rewrite Nat.ltb_irrefl. apply H. lia.
            + apply nth_ext with (d := default) (d' := default).
              * unfold replace_at. now rewrite length_map, length_seq, !Mlen.
              * intros k K. unfold replace_at in K |- *. rewrite length_map, length_seq, Mlen in K.
                rewrite nth_map_seq by (rewrite Mlen; exact K).
                destruct (Nat.eqb_spec k i) as [->|Ne].
                -- rewrite Mnth by exact K. now rewrite (proj2 (Nat.ltb_lt i (S i)) (Nat.lt_succ_diag_r i)).
                -- rewrite !Mnth by exact K.
                   destruct (Nat.ltb_spec k i), (Nat.ltb_spec k (S i)); try reflexivity; lia.
          - assert (Same : nth i vs default = nth i ws default).
            { destruct (H i ltac:(lia)) as [_ [_ Hq]]. unfold qrel, is_quot in Q, Hq.
              destruct (qfind qs (nth i ps 0)); [discriminate|exact Hq]. }
            replace (mix vs ws n (S i)) with (mix vs ws n i); [exact (lift_res_refl qs r f _ Eq (Rtyped i))|].
            apply nth_ext with (d := default) (d' := default); [now rewrite !Mlen|].
            intros k K. rewrite Mlen in K. rewrite !Mnth by exact K.
            destruct (Nat.eqb_spec k i) as [->|Ne].
            + rewrite Nat.ltb_irrefl, (proj2 (Nat.ltb_lt i (S i)) (Nat.lt_succ_diag_r i)). exact Same.
            + destruct (Nat.ltb_spec k i), (Nat.ltb_spec k (S i)); try reflexivity; lia. }
        apply (lift_res_trans qs r f vs (mix vs ws n i) (mix vs ws n (S i)) Eq).
        + intros t E. split; [exact (Vtyped t E)|split; apply Rtyped; exact E].
        + apply IH. lia.
        + exact Step. }
    replace ws with (mix vs ws n n); [apply Chain; lia|].
    apply nth_ext with (d := default) (d' := default); [rewrite Mlen; symmetry; exact Lw|].
    intros k K. rewrite Mlen in K. rewrite Mnth by exact K. now rewrite (proj2 (Nat.ltb_lt k n) K).
  Qed.

  Definition qrelated qs (ctx : list nat) (rho rho' : list V) : Prop :=
    List.length rho = List.length ctx /\ List.length rho' = List.length ctx /\
    forall k T, nth_error ctx k = Some T ->
      has_type T (nth k rho default) /\ has_type T (nth k rho' default) /\
      qrel qs T (nth k rho default) (nth k rho' default).

  Definition term_related qs (kind : option nat) (a b : V) : Prop :=
    match kind with
    | Some T => has_type T a /\ has_type T b /\ qrel qs T a b
    | None => a = b
    end.

  Lemma qargs_spec : forall qs ls ctx ps xs, qargs qs ls ctx ps xs = true ->
      List.length xs = List.length ps /\
      forall k, k < List.length ps -> qarg qs ls ctx (nth k ps 0) (nth k xs (SVar 0)) = true.
  Proof.
    induction ps as [|p ps IH]; intros [|x xs] Q; cbn in Q; try discriminate.
    - split; [reflexivity|intros k K; cbn in K; lia].
    - apply andb_true_iff in Q as [Q1 Q2]. destruct (IH xs Q2) as [L Hk]. split; [cbn; lia|].
      intros [|k] K; [exact Q1|cbn; apply Hk; cbn in K; lia].
  Qed.

  Lemma lift_args_related : forall qs ls ctx rho rho' ps xs, qrelated qs ctx rho rho' ->
      (forall x, In x xs -> term_related qs (qkind qs ls ctx x) (den rho x) (den rho' x)) ->
      qargs qs ls ctx ps xs = true -> args_related qs ps (map (den rho) xs) (map (den rho') xs).
  Proof.
    intros qs ls ctx rho rho' ps xs [_ [_ Hr]] Each Q. destruct (qargs_spec qs ls ctx ps xs Q) as [Lx Hx].
    split; [now rewrite length_map|]. split; [now rewrite length_map|].
    intros k K. specialize (Hx k K). rewrite <- Lx in K.
    rewrite (nth_indep (map (den rho) xs) default (den rho (SVar 0))) by (now rewrite length_map).
    rewrite (nth_indep (map (den rho') xs) default (den rho' (SVar 0))) by (now rewrite length_map).
    rewrite !map_nth. pose proof (Each _ (nth_In xs (SVar 0) K)) as E. unfold qarg in Hx.
    destruct (qkind qs ls ctx (nth k xs (SVar 0))) as [T|] eqn:Kx.
    - apply Nat.eqb_eq in Hx. subst T. exact E.
    - apply andb_true_iff in Hx as [Np Hv]. cbn in E. revert Hv E.
      destruct (nth k xs (SVar 0)) as [m|]; intros Hv E; [|discriminate].
      destruct (nth_error ctx m) as [U|] eqn:Nm; [|discriminate]. apply Nat.eqb_eq in Hv. subst U.
      cbn in E |- *. destruct (Hr m _ Nm) as [A [B _]]. rewrite <- E.
      split; [exact A|split; [exact A|]]. unfold qrel. unfold is_quot in Np.
      destruct (qfind qs (nth k ps 0)); [discriminate|reflexivity].
  Qed.

  Lemma args_typed : forall qs ps vs ws, args_related qs ps vs ws ->
      Forall2 has_type ps vs /\ Forall2 has_type ps ws.
  Proof.
    intros qs ps vs ws [Lv [Lw H]]. split; apply forall2_nth; try assumption; intros k K; apply H; exact K.
  Qed.

  Lemma qterm_op : forall qs ls ctx c xs, qterm qs ls ctx (SOp c xs) =
      (match lfind ls c with
       | Some (LiftDecl _ ps (Some _)) => qargs qs ls ctx ps xs
       | Some (LiftDecl _ _ None) => false
       | None => forallb (plain qs ls ctx) xs
       end && forallb (qterm qs ls ctx) xs).
  Proof. reflexivity. Qed.

  Lemma qterm_sound : forall qs ls eqc ctx rho rho', quotient_model qs ls eqc ->
      (forall c l, lfind ls c = Some l -> respects qs l) -> qrelated qs ctx rho rho' ->
      forall t, qterm qs ls ctx t = true -> term_related qs (qkind qs ls ctx t) (den rho t) (den rho' t).
  Proof.
    intros qs ls eqc ctx rho rho' M Rs Rel t. pose proof Rel as [Lr [Lr' Hr]].
    induction t as [k|c xs IH] using sterm_induction; intros Q.
    - cbn. unfold qslot. destruct (nth_error ctx k) as [T|] eqn:N.
      + destruct (Hr k T N) as [A [B C]]. destruct (is_quot qs T) eqn:Iq; cbn; [tauto|].
        unfold qrel, is_quot in *. destruct (qfind qs T); [discriminate|exact C].
      + cbn. apply nth_error_None in N. rewrite !nth_overflow by lia. reflexivity.
    - rewrite qterm_op in Q. apply andb_true_iff in Q as [Qh Qa].
      rewrite forallb_forall in Qa. rewrite Forall_forall in IH.
      assert (Each : forall x, In x xs -> term_related qs (qkind qs ls ctx x) (den rho x) (den rho' x))
        by (intros x I; exact (IH x I (Qa x I))).
      cbn [qkind sden]. revert Qh. destruct (lfind ls c) as [[f ps [r|]]|] eqn:Lc; intro Qh.
      + pose proof (lift_args_related qs ls ctx rho rho' ps xs Rel Each Qh) as Ar.
        destruct (find_some _ _ Lc) as [_ Ef]. apply Nat.eqb_eq in Ef. subst f.
        pose proof (Rs c _ Lc _ _ Ar) as Res. cbn in Res.
        destruct M as [_ [_ [_ Ml]]]. pose proof (Ml c _ Lc) as Tl. cbn in Tl.
        destruct (args_typed qs ps _ _ Ar) as [Tv Tw].
        destruct (is_quot qs r) eqn:Iq; cbn.
        * split; [exact (Tl _ Tv)|split; [exact (Tl _ Tw)|exact Res]].
        * unfold qrel, is_quot in *. destruct (qfind qs r); [discriminate|exact Res].
      + discriminate.
      + cbn. f_equal. apply map_ext_in. intros x I. pose proof (Each x I) as E.
        rewrite forallb_forall in Qh. pose proof (Qh x I) as P. unfold plain in P.
        destruct (qkind qs ls ctx x); [discriminate|exact E].
  Qed.

  Lemma qrelated_extend : forall qs ctx rho rho' T v, qequivalences qs -> qrelated qs ctx rho rho' ->
      has_type T v -> qrelated qs (ctx ++ [T]) (rho ++ [v]) (rho' ++ [v]).
  Proof.
    intros qs ctx rho rho' T v Eq [L [L' H]] Tv.
    split; [rewrite !length_app; cbn; lia|]. split; [rewrite !length_app; cbn; lia|].
    intros k U N. destruct (Nat.lt_ge_cases k (List.length ctx)) as [K|K].
    - rewrite nth_error_app1 in N by exact K. rewrite !app_nth1 by lia. exact (H k U N).
    - rewrite nth_error_app2 in N by exact K.
      assert (E : k = List.length ctx).
      { destruct (Nat.eq_dec k (List.length ctx)) as [E|E]; [exact E|].
        replace (k - List.length ctx) with (S (k - List.length ctx - 1)) in N by lia.
        destruct (k - List.length ctx - 1); cbn in N; discriminate. }
      subst k. rewrite Nat.sub_diag in N. cbn in N. inversion N; subst.
      rewrite !app_nth2 by lia. rewrite L, L', Nat.sub_diag. cbn.
      split; [exact Tv|split; [exact Tv|exact (proj1 (Eq U) v Tv)]].
  Qed.

  (* QR3, QR5, QR6. Under the opening, a formula that observes quotient
     values only by their equality and their lifts has one truth value for
     related representatives. *)
  Lemma qform_sound : forall qs ls eqc, quotient_model qs ls eqc -> qequivalences qs ->
      (forall c l, lfind ls c = Some l -> respects qs l) ->
      forall p ctx rho rho', qrelated qs ctx rho rho' -> qform qs ls ctx p = true ->
      (holds rho p <-> holds rho' p).
  Proof.
    intros qs ls eqc M Eq Rs p.
    induction p as [| |a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa b IHb|T b IHb|T b IHb|c xs];
      intros ctx rho rho' Rel Q; cbn in Q |- *.
    - tauto.
    - tauto.
    - apply andb_true_iff in Q as [Qa Qb]. rewrite (IHa _ _ _ Rel Qa), (IHb _ _ _ Rel Qb). tauto.
    - apply andb_true_iff in Q as [Qa Qb]. rewrite (IHa _ _ _ Rel Qa), (IHb _ _ _ Rel Qb). tauto.
    - apply andb_true_iff in Q as [Qa Qb]. rewrite (IHa _ _ _ Rel Qa), (IHb _ _ _ Rel Qb). tauto.
    - apply andb_true_iff in Q as [Qa Qb]. rewrite (IHa _ _ _ Rel Qa), (IHb _ _ _ Rel Qb). tauto.
    - split; intros A v Tv; specialize (A v Tv);
        pose proof (IHb (ctx ++ [T]) _ _ (qrelated_extend qs ctx rho rho' T v Eq Rel Tv) Q) as I; tauto.
    - split; intros [v [Tv A]]; exists v;
        pose proof (IHb (ctx ++ [T]) _ _ (qrelated_extend qs ctx rho rho' T v Eq Rel Tv) Q) as I; tauto.
    - apply andb_true_iff in Q as [Qt Qc]. rewrite forallb_forall in Qt.
      assert (Each : forall x, In x xs -> term_related qs (qkind qs ls ctx x) (den rho x) (den rho' x))
        by (intros x I; exact (qterm_sound qs ls eqc ctx rho rho' M Rs Rel x (Qt x I))).
      revert Qc. destruct (qeq_of qs c) as [[T C E R]|] eqn:Qe; intro Qc.
      + destruct xs as [|a [|b [|]]]; try discriminate.
        pose proof (Each a (or_introl eq_refl)) as Ra. pose proof (Each b (or_intror (or_introl eq_refl))) as Rb.
        revert Qc Ra Rb.
        destruct (qkind qs ls ctx a) as [A|], (qkind qs ls ctx b) as [B|]; intros Qc Ra Rb; try discriminate.
        apply andb_true_iff in Qc as [Ea Eb]. apply Nat.eqb_eq in Ea, Eb. subst A B.
        destruct M as [_ [Mo _]]. pose proof (Mo c _ Qe) as O. cbn in O. cbn [map]. rewrite !O.
        destruct (Eq T) as [_ [Sy Tr]]. destruct Ra as [A1 [A2 A3]], Rb as [B1 [B2 B3]].
        split; intro Hab.
        * apply (Tr _ (den rho b) _ A2 B1 B2); [|exact B3].
          exact (Tr _ (den rho a) _ A2 A1 B1 (Sy _ _ A1 A2 A3) Hab).
        * apply (Tr _ (den rho' a) _ A1 A2 B1); [exact A3|].
          exact (Tr _ (den rho' b) _ A2 B2 B1 Hab (Sy _ _ B1 B2 B3)).
      + revert Qc. destruct (lfind ls c) as [[f ps [r|]]|] eqn:Lc; intro Qc; try discriminate.
        * pose proof (lift_args_related qs ls ctx rho rho' ps xs Rel Each Qc) as Ar.
          destruct (find_some _ _ Lc) as [_ Ef]. apply Nat.eqb_eq in Ef. subst f.
          exact (Rs c _ Lc _ _ Ar).
        * replace (map (den rho') xs) with (map (den rho) xs); [tauto|].
          apply map_ext_in. intros x I. pose proof (Each x I) as Ex.
          rewrite forallb_forall in Qc. pose proof (Qc x I) as P. unfold plain in P.
          destruct (qkind qs ls ctx x); [discriminate|exact Ex].
  Qed.

  (* SCHEMA-086 to SCHEMA-088. An accepted quotient Law: every relation is
     an equivalence, every lift it uses respects the relations of its
     quotient parameters, and the opened Law has one truth value for every
     choice of related representatives, so it is a statement about the
     classes. A Law that is itself an independence claim is read at
     representatives, which is what QR4 consumes. *)
  Theorem quotient_check_sound : forall qs ls eqc exemptable claims ctx hs g,
      quotient_check qs ls eqc exemptable claims ctx hs g = true ->
      existsb (lift_exempt qs eqc exemptable (ctx, hs, g)) ls = false ->
      quotient_model qs ls eqc -> Forall claim_valid claims ->
      qequivalences qs /\
      (forall rho rho', qrelated qs ctx rho rho' ->
         (holds rho g <-> holds rho' g) /\ Forall (fun h => holds rho h <-> holds rho' h) hs).
  Proof.
    intros qs ls eqc exemptable claims ctx hs g Qc Ex M F.
    unfold quotient_check in Qc. repeat rewrite andb_true_iff in Qc. destruct Qc as [[[Wf Ev] Fm] Li].
    pose proof (check_equivalences qs ls eqc claims M F Ev) as Eq. split; [exact Eq|].
    assert (Rs : forall c l, lfind ls c = Some l -> respects qs l).
    { intros c [f ps r] Lc. destruct (find_some _ _ Lc) as [I _].
      pose proof (proj1 (forallb_forall _ _) Li _ I) as Ll.
      destruct (lift_exempt qs eqc exemptable (ctx, hs, g) (LiftDecl f ps r)) eqn:E.
      - exfalso. assert (X : existsb (lift_exempt qs eqc exemptable (ctx, hs, g)) ls = true)
          by (apply existsb_exists; exists (LiftDecl f ps r); auto). congruence.
      - cbv beta in Ll. rewrite E in Ll. cbn in Ll. exact (independence_all qs ls eqc c f ps r claims M Wf F Eq Lc Ll). }
    intros rho rho' Rel. cbn in Fm. apply andb_true_iff in Fm as [Fg Fh].
    split; [exact (qform_sound qs ls eqc M Eq Rs g ctx rho rho' Rel Fg)|].
    apply Forall_forall. intros h I. rewrite forallb_forall in Fh.
    exact (qform_sound qs ls eqc M Eq Rs h ctx rho rho' Rel (Fh h I)).
  Qed.
End QuotientSemantics.

(* SCHEMA-086 (QR6). The Law at classes: for any type of classes whose
   class map identifies exactly the related values, a property that
   related representatives agree on holds of a class through one
   representative exactly when it holds through all of them. *)
Theorem class_reading : forall (V K : Type) (cls : V -> K) (C : V -> Prop) (R : V -> V -> Prop) (P : V -> Prop),
    (forall x y, C x -> C y -> (cls x = cls y <-> R x y)) ->
    (forall x y, C x -> C y -> R x y -> (P x <-> P y)) ->
    forall k, (exists x, C x /\ cls x = k) ->
    ((exists x, C x /\ cls x = k /\ P x) <-> (forall x, C x -> cls x = k -> P x)).
Proof.
  intros V K cls C R P Ker Inv k [x0 [C0 E0]]. split.
  - intros [x [Cx [Ex Px]]] y Cy Ey. apply (Inv x y Cx Cy); [|exact Px].
    apply (proj1 (Ker x y Cx Cy)). congruence.
  - intros All. exists x0. auto.
Qed.

(* SCHEMA-088. A component of a constructed pair is the part it was built
   from; a pair of ordinary components is a dependent pair whose second
   type does not depend on the first. *)
Theorem pair_components : forall (A B : Type) (a : A) (b : B),
    Datatypes.fst (a, b) = a /\ Datatypes.snd (a, b) = b.
Proof. split; reflexivity. Qed.

Theorem pair_sigma : forall (A B : Type) (a : A) (b : B),
    projT1 (existT (fun _ : A => B) a b) = a /\ projT2 (existT (fun _ : A => B) a b) = b.
Proof. split; reflexivity. Qed.

(* SCHEMA-094. The congruent scalar reading (evidence_reads.cpp). An
   equality at a type without a scalar reading that the sequent requires
   becomes a condition that implies it: `top` along equations in force,
   the equality of the operands of one read of equal collections or of
   one call of a function parameter, and falsity otherwise. A read's
   witness is no operand. `read` is any meaning of a read, `same` any
   relation that implies equality (the paths of `path_sound`), `scalar`
   any choice of the operands compared directly. *)
Section ReadCongruence.
  Inductive cgterm : Type :=
  | CgLeaf (k : nat)
  | CgRead (s i : cgterm)
  | CgCall (f : nat) (args : list cgterm).

  Inductive cgcond : Type := CgTop | CgBottom | CgEq (a b : cgterm) | CgAnd (p q : cgcond).

  Context {V : Type} (leaf : nat -> V) (func : nat -> list V -> V) (read : V -> V -> V).

  Fixpoint cgden (t : cgterm) : V :=
    match t with
    | CgLeaf k => leaf k
    | CgRead s i => read (cgden s) (cgden i)
    | CgCall f args => func f (map cgden args)
    end.

  Fixpoint cgholds (c : cgcond) : Prop :=
    match c with
    | CgTop => True
    | CgBottom => False
    | CgEq a b => cgden a = cgden b
    | CgAnd p q => cgholds p /\ cgholds q
    end.

  (* `instances a` lists the other sides of the instances of universal
     equations in force whose one side is `a` (`premise_instance`). *)
  Context (same : cgterm -> cgterm -> bool) (scalar : cgterm -> bool) (instances : cgterm -> list cgterm).
  Hypothesis same_sound : forall a b, same a b = true -> cgden a = cgden b.
  Hypothesis instances_sound : forall a a', In a' (instances a) -> cgden a = cgden a'.

  Definition cgand (p q : cgcond) : cgcond :=
    match p, q with
    | CgTop, _ => q
    | _, CgBottom => q
    | CgBottom, _ => p
    | _, _ => CgAnd p q
    end.

  Lemma cgand_holds : forall p q, cgholds (cgand p q) -> cgholds p /\ cgholds q.
  Proof. intros [] []; simpl; tauto. Qed.

  Fixpoint first_condition (f : cgterm -> cgcond) (xs : list cgterm) : cgcond :=
    match xs with
    | [] => CgBottom
    | x :: rest => match f x with CgBottom => first_condition f rest | c => c end
    end.

  Lemma first_condition_holds : forall (f : cgterm -> cgcond) xs,
      cgholds (first_condition f xs) -> exists x, In x xs /\ cgholds (f x).
  Proof.
    intros f xs. induction xs as [|x xs IH]; [simpl; intro H; contradiction|].
    simpl. destruct (f x) eqn:E; intro H; try (exists x; split; [now left | rewrite E; exact H]).
    destruct (IH H) as [y [I Y]]. exists y. split; [now right | exact Y].
  Qed.

  (* One read of equal collections, or one call of a function. *)
  Definition congruent_condition (rec : cgterm -> cgterm -> cgcond) (a b : cgterm) : cgcond :=
    match a, b with
    | CgRead s i, CgRead s' i' => if same s s' then (if scalar i then CgEq i i' else rec i i') else CgBottom
    | CgCall f xs, CgCall g ys =>
        if Nat.eqb f g && Nat.eqb (List.length xs) (List.length ys)
        then fold_right (fun p c => cgand c (if scalar (fst p) then CgEq (fst p) (snd p) else rec (fst p) (snd p)))
               CgTop (combine xs ys)
        else CgBottom
    | _, _ => CgBottom
    end.

  Lemma congruent_condition_sound : forall rec, (forall x y, cgholds (rec x y) -> cgden x = cgden y) ->
      forall a b, cgholds (congruent_condition rec a b) -> cgden a = cgden b.
  Proof.
    intros rec R a b H. unfold congruent_condition in H.
    destruct a as [n|s i|f xs], b as [m|s' i'|g ys]; simpl in H; try contradiction.
    - destruct (same s s') eqn:S; [|exact (False_ind _ H)]. simpl.
      rewrite (same_sound _ _ S). f_equal.
      destruct (scalar i); simpl in H; [exact H | exact (R _ _ H)].
    - destruct (Nat.eqb f g && Nat.eqb (List.length xs) (List.length ys)) eqn:C; [|exact (False_ind _ H)].
      apply andb_true_iff in C as [F L]. apply Nat.eqb_eq in F, L. subst g. simpl. f_equal.
      revert ys L H. induction xs as [|x xs IHx]; intros [|y ys] L H; simpl in *; try discriminate; auto.
      apply cgand_holds in H as [Hrest Hxy]. f_equal.
      + destruct (scalar x); simpl in Hxy; [exact Hxy | exact (R _ _ Hxy)].
      + apply IHx; [lia | exact Hrest].
  Qed.

  Fixpoint sufficient_condition (fuel : nat) (a b : cgterm) : cgcond :=
    if same a b then CgTop else
    match fuel with
    | O => CgBottom
    | S k =>
        match congruent_condition (sufficient_condition k) a b with
        | CgBottom =>
            match first_condition (fun a' => sufficient_condition k a' b) (instances a) with
            | CgBottom => first_condition (fun b' => sufficient_condition k b' a) (instances b)
            | c => c
            end
        | c => c
        end
    end.

  Theorem sufficient_sound : forall fuel a b, cgholds (sufficient_condition fuel a b) -> cgden a = cgden b.
  Proof.
    induction fuel as [|k IH]; intros a b H; simpl in H.
    - destruct (same a b) eqn:E; [now apply same_sound | contradiction].
    - destruct (same a b) eqn:E; [now apply same_sound|].
      pose proof (congruent_condition_sound (sufficient_condition k) IH a b) as Hc.
      assert (Ha : cgholds (first_condition (fun a' => sufficient_condition k a' b) (instances a)) ->
                   cgden a = cgden b).
      { intro F. destruct (first_condition_holds _ _ F) as [a' [I S]].
        rewrite (instances_sound a a' I). exact (IH _ _ S). }
      assert (Hb : cgholds (first_condition (fun b' => sufficient_condition k b' a) (instances b)) ->
                   cgden a = cgden b).
      { intro F. destruct (first_condition_holds _ _ F) as [b' [I S]].
        rewrite (instances_sound b b' I). symmetry. exact (IH _ _ S). }
      revert H Hc Ha Hb.
      destruct (congruent_condition (sufficient_condition k) a b); intros H Hc Ha Hb; try exact (Hc H).
      revert H Ha Hb.
      destruct (first_condition (fun a' => sufficient_condition k a' b) (instances a)); intros H Ha Hb;
        try exact (Ha H).
      exact (Hb H).
  Qed.

  (* The fact added for two scalar reads: equal collections and equal
     indices give equal reads. *)
  Theorem read_congruence : forall s s' i i',
      cgden s = cgden s' -> cgden i = cgden i' -> cgden (CgRead s i) = cgden (CgRead s' i').
  Proof. intros s s' i i' S I. simpl. now rewrite S, I. Qed.
End ReadCongruence.

(* Inside its bound a read is one value, whatever shows the bound. *)
Theorem read_witness_irrelevant : forall (A : Type) (xs : list A) i (d d' : A),
    i < List.length xs -> nth i xs d = nth i xs d'.
Proof. intros A xs i d d' L. now apply nth_indep. Qed.

(* A required proposition replaced by a condition that implies it makes
   the sequent stronger: its proof proves the original one. *)
Theorem sufficient_strengthening : forall (H C E : Prop), (C -> E) -> (H -> C) -> H -> E.
Proof. intros H C E I P h. exact (I (P h)). Qed.

(* SCHEMA-029, SCHEMA-068. The structural reduction over equations
   (`Reduction` in evidence_schema.cpp). An equation that the sequent assumes
   or decides is its own token, [meaning]. An equation that it requires
   becomes a condition that implies it, [sufficient], such as the equations
   of the arguments of two calls (`binary_congruence`). That condition has no
   converse, so an equation that an assumption in force can give is required
   as the disjunction of itself and the condition. *)
Section StatedEquations.
  Context {L : Type} (same : L -> L -> bool) (meaning sufficient : L -> Prop).
  Hypothesis sufficient_meaning : forall e, sufficient e -> meaning e.

  Inductive equational : Type :=
  | EqTop | EqBottom | EqLeaf (e : L) | EqBoth (p q : equational) | EqEither (p q : equational)
  | EqArrow (p q : equational) | EqIff (p q : equational).

  Fixpoint equational_meaning p : Prop :=
    match p with
    | EqTop => True
    | EqBottom => False
    | EqLeaf e => meaning e
    | EqBoth p q => equational_meaning p /\ equational_meaning q
    | EqEither p q => equational_meaning p \/ equational_meaning q
    | EqArrow p q => equational_meaning p -> equational_meaning q
    | EqIff p q => (equational_meaning p -> equational_meaning q) /\ (equational_meaning q -> equational_meaning p)
    end.

  (* What an assumption can give: itself, a conjunct, a case or the
     conclusion of an implication, never an antecedent. *)
  Fixpoint given_equations p : list L :=
    match p with
    | EqTop | EqBottom => []
    | EqLeaf e => [e]
    | EqBoth p q | EqEither p q | EqIff p q => given_equations p ++ given_equations q
    | EqArrow _ q => given_equations q
    end.

  (* The reduced goal under the equations given so far. The antecedent of an
     implication is in force for its conclusion alone. *)
  Fixpoint required (given : list L) p : Prop :=
    match p with
    | EqTop => True
    | EqBottom => False
    | EqLeaf e => if existsb (same e) given then meaning e \/ sufficient e else sufficient e
    | EqBoth p q => required given p /\ required given q
    | EqEither p q => required given p \/ required given q
    | EqArrow p q => equational_meaning p -> required (given_equations p ++ given) q
    | EqIff p q => (equational_meaning p -> required (given_equations p ++ given) q) /\
                   (equational_meaning q -> required (given_equations q ++ given) p)
    end.

  Theorem required_sound : forall p given, required given p -> equational_meaning p.
  Proof.
    induction p as [| |e|p IHp q IHq|p IHp q IHq|p _ q IHq|p IHp q IHq]; intros given H; cbn in *.
    - exact I.
    - exact H.
    - destruct (existsb (same e) given); [destruct H as [H|H]|]; auto.
    - split; [apply (IHp given) | apply (IHq given)]; tauto.
    - destruct H as [H|H]; [left; exact (IHp given H) | right; exact (IHq given H)].
    - intro P. exact (IHq _ (H P)).
    - destruct H as [F B]. split; intro P; [exact (IHq _ (F P)) | exact (IHp _ (B P))].
  Qed.

  Theorem stated_sequent_sound : forall hs p,
      (Forall equational_meaning hs -> required (flat_map given_equations hs) p) ->
      Forall equational_meaning hs -> equational_meaning p.
  Proof. intros hs p R F. exact (required_sound p _ (R F)). Qed.

  (* The disjunction loses nothing: an assumption proves its own statement.
     Without it `f(x) == f(y)` under `P ==> f(x) == f(y)` and `P` asked for
     `x == y`. *)
  Hypothesis same_itself : forall e, same e e = true.
  Theorem assumption_required : forall p given,
      (forall e, In e (given_equations p) -> In e given) -> equational_meaning p -> required given p.
  Proof.
    induction p as [| |e|p IHp q IHq|p IHp q IHq|p _ q IHq|p IHp q IHq]; intros given S H; cbn in *.
    - exact I.
    - exact H.
    - replace (existsb (same e) given) with true; [now left|]. symmetry. apply existsb_exists.
      exists e. split; [apply S; now left | apply same_itself].
    - split; [apply IHp | apply IHq]; try tauto; intros e E; apply S, in_or_app; tauto.
    - destruct H as [H|H]; [left; apply IHp | right; apply IHq]; auto;
        intros e E; apply S, in_or_app; tauto.
    - intro P. apply IHq; auto. intros e E. apply in_or_app. right. auto.
    - destruct H as [F B]. split; intro P; [apply IHq | apply IHp]; auto;
        intros e E; apply in_or_app; right; apply S, in_or_app; tauto.
  Qed.
End StatedEquations.
