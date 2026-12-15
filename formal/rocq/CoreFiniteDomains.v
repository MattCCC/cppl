(* C++L 1.2.0 / proof-only mathematical domains.
   These operations have no runtime representation.  This module defines the
   finite mathematical interpretation, not the source-level @Seq/@Set/@Map
   grammar, which must be connected independently by the frontend. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Module Seq.
  Definition t (A : Type) := list A.
  Definition empty {A : Type} : t A := [].
  Definition singleton {A : Type} (x : A) : t A := [x].
  Definition append {A : Type} (xs ys : t A) : t A := xs ++ ys.
  Definition length {A : Type} (xs : t A) := List.length xs.
  Definition at_index {A : Type} (xs : t A) (index : nat) : option A := nth_error xs index.
  Definition update {A : Type} (xs : t A) (index : nat) (value : A) : option (t A) :=
    if index <? List.length xs then Some (firstn index xs ++ value :: skipn (S index) xs)
    else None.
  Theorem append_length : forall A (xs ys : t A),
      length (append xs ys) = length xs + length ys.
  Proof. intros. apply length_app. Qed.
  Theorem at_outside : forall A (xs : t A) index,
      length xs <= index -> at_index xs index = None.
  Proof. intros. unfold at_index. now apply nth_error_None. Qed.
  Theorem singleton_at : forall A (x : A), at_index (singleton x) 0 = Some x.
  Proof. reflexivity. Qed.
  Theorem append_left_at : forall A (xs ys : t A) index,
      index < length xs -> at_index (append xs ys) index = at_index xs index.
  Proof. intros. unfold at_index, append. now rewrite nth_error_app1 by assumption. Qed.
  Theorem update_length : forall A (xs : t A) index value ys,
      update xs index value = Some ys -> length ys = length xs.
  Proof.
    intros A xs index value ys H.
    unfold update in H.
    destruct (index <? List.length xs) eqn:B; [|discriminate].
    apply Nat.ltb_lt in B. inversion H; subst; clear H.
    unfold length in *. rewrite length_app. change (List.length (firstn index xs) + S (List.length (skipn (S index) xs)) = List.length xs).
    rewrite firstn_length_le by lia.
    rewrite length_skipn. lia.
  Qed.
  Theorem update_at : forall A (xs : t A) index value,
      index < length xs -> at_index (firstn index xs ++ value :: skipn (S index) xs) index = Some value.
  Proof.
    intros A xs index value H.
    unfold at_index. unfold length in H.
    rewrite nth_error_app2 by (rewrite firstn_length_le; lia).
    rewrite firstn_length_le by lia.
    replace (index - index) with 0 by lia.
    reflexivity.
  Qed.
End Seq.

Module FinSet.
  Section WithEquality.
  Context {A : Type} (eqb : A -> A -> bool).
  Definition t := list A.
  Definition member (item : A) (items : t) : bool := existsb (eqb item) items.
  Definition insert (item : A) (items : t) : t :=
    if member item items then items else item :: items.
  Definition remove (item : A) (items : t) : t :=
    filter (fun other => negb (eqb item other)) items.
  Definition subset (left right : t) : bool := forallb (fun item => member item right) left.
  Definition union (left right : t) : t := fold_right insert right left.
  Hypothesis equality_sound : forall x y, eqb x y = true <-> x = y.
  Theorem member_exact : forall x xs, member x xs = true <-> In x xs.
  Proof.
    intros x xs. unfold member. rewrite existsb_exists.
    split.
    - intros [y [InY Eq]]. apply equality_sound in Eq. subst; assumption.
    - intros InX. exists x. split; [assumption|]. now apply equality_sound.
  Qed.
  Theorem insert_member : forall x xs, member x (insert x xs) = true.
  Proof.
    intros x xs. unfold insert.
    destruct (member x xs) eqn:E; [assumption|].
    apply member_exact. now left.
  Qed.
  Theorem remove_absent : forall x xs, member x (remove x xs) = false.
  Proof.
    intros x xs.
    destruct (member x (remove x xs)) eqn:E; [|reflexivity].
    apply member_exact in E.
    unfold remove in E. apply filter_In in E as [_ NE].
    apply negb_true_iff in NE.
    rewrite (proj2 (equality_sound x x) eq_refl) in NE. discriminate.
  Qed.
  Theorem subset_exact : forall xs ys,
      subset xs ys = true <-> forall x, In x xs -> In x ys.
  Proof.
    intros xs ys. unfold subset. rewrite forallb_forall.
    split.
    - intros H x InX. apply member_exact. now apply H.
    - intros H x InX. apply member_exact. now apply H.
  Qed.
  End WithEquality.
End FinSet.

Module Map.
  Section WithEquality.
  Context {K V : Type} (eqb : K -> K -> bool).
  Definition t := list (K * V).
  Fixpoint lookup (key : K) (items : t) : option V :=
    match items with
    | [] => None
    | (k, v) :: rest => if eqb key k then Some v else lookup key rest
    end.
  Definition put (key : K) (value : V) (items : t) : t :=
    (key, value) :: filter (fun pair => negb (eqb key (fst pair))) items.
  Definition erase (key : K) (items : t) : t :=
    filter (fun pair => negb (eqb key (fst pair))) items.
  Hypothesis eqb_exact : forall x y, eqb x y = true <-> x = y.
  Theorem lookup_put_same : forall key value items,
      lookup key (put key value items) = Some value.
  Proof.
    intros. unfold put. simpl.
    rewrite (proj2 (eqb_exact key key) eq_refl). reflexivity.
  Qed.
  Theorem lookup_erase_none : forall key items,
      lookup key (erase key items) = None.
  Proof.
    intros key items. induction items as [|[k v] rest IH]; simpl; auto.
    destruct (eqb key k) eqn:E; simpl.
    - exact IH.
    - rewrite E. exact IH.
  Qed.
  Theorem lookup_erase_other : forall key other items,
      key <> other -> lookup other (erase key items) = lookup other items.
  Proof.
    intros key other items NE.
    induction items as [|[k v] rest IH]; simpl; auto.
    destruct (eqb key k) eqn:Remove; simpl.
    - apply eqb_exact in Remove. subst k.
      assert (Other : eqb other key = false).
      { destruct (eqb other key) eqn:E; [|reflexivity].
        apply eqb_exact in E. exfalso. apply NE. symmetry. exact E. }
      rewrite Other. exact IH.
    - destruct (eqb other k); simpl; auto.
  Qed.
  Theorem lookup_put_other : forall key other value items,
      key <> other -> lookup other (put key value items) = lookup other items.
  Proof.
    intros key other value items NE.
    unfold put. simpl.
    assert (Other : eqb other key = false).
    { destruct (eqb other key) eqn:E; [|reflexivity].
      apply eqb_exact in E. exfalso. apply NE. symmetry. exact E. }
    rewrite Other.
    exact (lookup_erase_other key other items NE).
  Qed.
  End WithEquality.
End Map.
(* Extensional observation relations: these use the same list operations as
   above. In particular, membership and lookup do not depend on the order of
   a finite support, and absent map values carry no observable information. *)
Module Observation.
Section Sequence.
Context {A : Type}.
Variable related : A -> A -> Prop.
Hypothesis related_refl : forall x, related x x.
Hypothesis related_sym : forall x y, related x y -> related y x.
Hypothesis related_trans : forall x y z, related x y -> related y z -> related x z.
Definition sequence_equiv (xs ys : list A) : Prop :=
  length xs = length ys /\
  forall i x y, nth_error xs i = Some x -> nth_error ys i = Some y -> related x y.
Lemma sequence_equiv_refl : forall xs, sequence_equiv xs xs.
Proof.
  intro xs. split; [reflexivity|].
  intros i x y X Y. rewrite X in Y. inversion Y; subst. apply related_refl.
Qed.
Lemma sequence_equiv_sym : forall xs ys, sequence_equiv xs ys -> sequence_equiv ys xs.
Proof.
  intros xs ys [Lengths Observes]. split; [symmetry; exact Lengths|].
  intros i x y X Y. apply related_sym. eapply Observes; eauto.
Qed.
Lemma sequence_equiv_trans : forall xs ys zs,
  sequence_equiv xs ys -> sequence_equiv ys zs -> sequence_equiv xs zs.
Proof.
  intros xs ys zs [XY Axy] [YZ Ayz]. split; [congruence|].
  intros i x z X Z.
  destruct (nth_error ys i) as [y|] eqn:Y.
  - eapply related_trans; [eapply Axy; eauto|eapply Ayz; eauto].
  - apply nth_error_None in Y. rewrite <- XY in Y.
    apply nth_error_None in Y. rewrite X in Y. discriminate.
Qed.
Lemma sequence_equiv_observes : forall xs ys i x,
  sequence_equiv xs ys -> nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ related x y.
Proof.
  intros xs ys i x [Lengths Observes] X.
  destruct (nth_error ys i) as [y|] eqn:Y.
  - exists y. split; [reflexivity|]. eapply Observes; eauto.
  - apply nth_error_None in Y. rewrite <- Lengths in Y.
    apply nth_error_None in Y. congruence.
Qed.
End Sequence.

Section FiniteSet.
Context {A : Type}.
Definition set_equiv (xs ys : list A) : Prop := forall x, In x xs <-> In x ys.
Lemma set_equiv_refl : forall xs, set_equiv xs xs.
Proof. unfold set_equiv. tauto. Qed.
Lemma set_equiv_sym : forall xs ys, set_equiv xs ys -> set_equiv ys xs.
Proof. unfold set_equiv. intros xs ys H x. specialize (H x). tauto. Qed.
Lemma set_equiv_trans : forall xs ys zs,
  set_equiv xs ys -> set_equiv ys zs -> set_equiv xs zs.
Proof. unfold set_equiv. intros xs ys zs H J x. specialize (H x). specialize (J x). tauto. Qed.
Lemma set_equiv_duplicate : forall x xs, In x xs -> set_equiv (x :: xs) xs.
Proof. unfold set_equiv. intros x xs H y. simpl. split; [intros [E|I]; [now subst|exact I]|auto]. Qed.
Lemma set_equiv_swap : forall x y xs, set_equiv (x :: y :: xs) (y :: x :: xs).
Proof. unfold set_equiv. simpl. tauto. Qed.

(* A support witnesses finiteness of an arbitrary membership observation;
   the converse implication is deliberately not required by the generator. *)
Definition finite_support (member : A -> Prop) : Prop :=
  exists keys : list A, forall key, member key -> In key keys.
Lemma finite_support_list : forall keys : list A, finite_support (fun k => In k keys).
Proof. intro keys. exists keys. auto. Qed.
Lemma finite_support_subset : forall p q,
  finite_support q -> (forall x, p x -> q x) -> finite_support p.
Proof. intros p q [keys Cover] Sub. exists keys. auto. Qed.
Lemma finite_support_union : forall p q,
  finite_support p -> finite_support q -> finite_support (fun x => p x \/ q x).
Proof.
  intros p q [xs X] [ys Y]. exists (xs ++ ys).
  intros x [P|Q]; apply in_or_app; [left; auto|right; auto].
Qed.
Lemma finite_support_congruent : forall p q,
  (forall x, p x <-> q x) -> finite_support p -> finite_support q.
Proof. intros p q E H. eapply finite_support_subset; [exact H|]. intros x Q. now apply E. Qed.
End FiniteSet.

Section Map.
Context {K V : Type}.
Variable eqb : K -> K -> bool.
Variable related : V -> V -> Prop.
Hypothesis related_refl : forall x, related x x.
Hypothesis related_sym : forall x y, related x y -> related y x.
Hypothesis related_trans : forall x y z, related x y -> related y z -> related x z.
Definition option_related (x y : option V) : Prop :=
  match x, y with
  | None, None => True
  | Some a, Some b => related a b
  | _, _ => False
  end.
Definition map_equiv (xs ys : list (K * V)) : Prop :=
  forall key, option_related (Map.lookup eqb key xs) (Map.lookup eqb key ys).
Lemma option_related_refl : forall x, option_related x x.
Proof. destruct x; simpl; auto. Qed.
Lemma option_related_sym : forall x y, option_related x y -> option_related y x.
Proof. destruct x, y; simpl; auto. Qed.
Lemma option_related_trans : forall x y z,
  option_related x y -> option_related y z -> option_related x z.
Proof. destruct x, y, z; simpl; intros; try contradiction; auto; eauto. Qed.
Lemma map_equiv_refl : forall xs, map_equiv xs xs.
Proof. intros xs k. apply option_related_refl. Qed.
Lemma map_equiv_sym : forall xs ys, map_equiv xs ys -> map_equiv ys xs.
Proof. intros xs ys H k. apply option_related_sym. apply H. Qed.
Lemma map_equiv_trans : forall xs ys zs,
  map_equiv xs ys -> map_equiv ys zs -> map_equiv xs zs.
Proof. intros xs ys zs H J k. eapply option_related_trans; [apply H|apply J]. Qed.
Lemma map_equiv_present : forall xs ys key value,
  map_equiv xs ys -> Map.lookup eqb key xs = Some value ->
  exists other, Map.lookup eqb key ys = Some other /\ related value other.
Proof.
  intros xs ys key value E X. specialize (E key). rewrite X in E.
  destruct (Map.lookup eqb key ys) as [other|]; simpl in E; [|contradiction].
  exists other. auto.
Qed.
Lemma map_equiv_absent : forall xs ys key,
  map_equiv xs ys -> Map.lookup eqb key xs = None -> Map.lookup eqb key ys = None.
Proof.
  intros xs ys key E X. specialize (E key). rewrite X in E.
  destruct (Map.lookup eqb key ys); simpl in E; [contradiction|reflexivity].
Qed.
Hypothesis eqb_exact : forall x y, eqb x y = true <-> x = y.
Lemma map_equiv_put : forall xs ys key x y,
  map_equiv xs ys -> related x y -> map_equiv (Map.put eqb key x xs) (Map.put eqb key y ys).
Proof.
  intros xs ys key x y E R other.
  destruct (eqb key other) eqn:B.
  - apply eqb_exact in B. subst other.
    rewrite !Map.lookup_put_same by exact eqb_exact. exact R.
  - assert (NE : key <> other) by (intro H; subst; rewrite (proj2 (eqb_exact other other) eq_refl) in B; discriminate).
    rewrite !Map.lookup_put_other by assumption. apply E.
Qed.
Lemma map_equiv_erase : forall xs ys key,
  map_equiv xs ys -> map_equiv (Map.erase eqb key xs) (Map.erase eqb key ys).
Proof.
  intros xs ys key E other. destruct (eqb key other) eqn:B.
  - apply eqb_exact in B. subst other. rewrite !Map.lookup_erase_none. exact I.
  - assert (NE : key <> other) by (intro H; subst; rewrite (proj2 (eqb_exact other other) eq_refl) in B; discriminate).
    rewrite !Map.lookup_erase_other by assumption. apply E.
Qed.
End Map.
End Observation.
Section QuotientSupport.
Context {A : Type}.
Variable related : A -> A -> Prop.
Hypothesis relation_sym : forall x y, related x y -> related y x.
Hypothesis relation_trans : forall x y z, related x y -> related y z -> related x z.
Definition respects_keys (member : A -> Prop) : Prop :=
  forall x y, related x y -> (member x <-> member y).
Definition support_modulo (member : A -> Prop) (keys : list A) : Prop :=
  forall x, member x -> exists key, In key keys /\ related key x.
Lemma support_modulo_transport : forall p q keys,
  (forall x, p x <-> q x) -> support_modulo p keys -> support_modulo q keys.
Proof. intros p q keys E H x Q. apply H. now apply E. Qed.
Lemma support_modulo_union : forall p q xs ys,
  support_modulo p xs -> support_modulo q ys ->
  support_modulo (fun x => p x \/ q x) (xs ++ ys).
Proof.
  intros p q xs ys P Q x [HP|HQ].
  - destruct (P x HP) as [k [I R]]. exists k. split; [apply in_or_app; now left|exact R].
  - destruct (Q x HQ) as [k [I R]]. exists k. split; [apply in_or_app; now right|exact R].
Qed.
Lemma support_modulo_replace : forall p x y keys,
  related y x -> support_modulo p (x :: keys) -> support_modulo p (y :: keys).
Proof.
  intros p x y keys R C k K. destruct (C k K) as [w [[E|I] Related]].
  - subst w. exists y. split; [now left|eapply relation_trans; eauto].
  - exists w. split; [now right|exact Related].
Qed.
Lemma representative_membership : forall p key x,
  respects_keys p -> related key x -> p x -> p key.
Proof. intros p key x R E H. apply (proj2 (R key x E)). exact H. Qed.
End QuotientSupport.
(* Restrict equivalence to the inhabitants of the declared key type, exactly
   as the compiler's new guarded congruence does. This prevents a refined key
   from manufacturing membership of an invalid representative. *)
Section RefinedSupport.
Context {A : Type}.
Variables (valid : A -> Prop) (related : A -> A -> Prop).
Definition valid_support (member : A -> Prop) (keys : list A) : Prop :=
  forall x, member x -> exists key, In key keys /\ valid key /\ related key x.
Definition valid_key_congruence (member : A -> Prop) : Prop :=
  forall x y, valid x -> valid y -> related x y -> (member x <-> member y).
Lemma valid_support_implies_support : forall member keys,
  valid_support member keys -> support_modulo related member keys.
Proof.
  intros member keys H x Present.
  destruct (H x Present) as [key [I [_ R]]]. exists key. auto.
Qed.
Lemma valid_support_union : forall p q xs ys,
  valid_support p xs -> valid_support q ys ->
  valid_support (fun x => p x \/ q x) (xs ++ ys).
Proof.
  intros p q xs ys P Q x [L|R].
  - destruct (P x L) as [key [I [V E]]]. exists key. split; [apply in_or_app; now left|auto].
  - destruct (Q x R) as [key [I [V E]]]. exists key. split; [apply in_or_app; now right|auto].
Qed.
Lemma valid_support_representative : forall member keys x,
  valid_support member keys -> valid_key_congruence member ->
  (forall y, member y -> valid y) -> member x ->
  exists key, In key keys /\ valid key /\ member key /\ related key x.
Proof.
  intros member keys x Cover Cong PresentValid Present.
  destruct (Cover x Present) as [key [I [V R]]].
  exists key. repeat split; try assumption.
  apply (proj2 (Cong key x V (PresentValid x Present) R)). exact Present.
Qed.
End RefinedSupport.
