(* Scope checks on core terms and propositions. These are used when a contract
   is independently reconstructed from VIR: introducing a result binder must
   not capture an argument, and a postcondition must not read an absent slot. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import Syntax Semantics.
Import ListNotations.
Local Open Scope nat_scope.
Module CompilationScopedLogic.
Fixpoint scoped_term n t : bool :=
  match t with
  | Var i => i <? n
  | Lit _ _ _ | FLit _ _ => true
  | Call _ ts | Prim _ _ _ ts | FPrim _ _ ts => forallb (scoped_term n) ts
  | Proj _ _ x => scoped_term n x
  | Elem _ x y => scoped_term n x && scoped_term n y
  end.
Fixpoint scoped_prop n p : bool :=
  match p with
  | PEq _ a b => scoped_term n a && scoped_term n b
  | PAll _ q | PEx _ q => scoped_prop (S n) q
  | PImp a b | PAnd a b | POr a b => scoped_prop n a && scoped_prop n b
  | PFalse => true
  end.
Definition under_binder (f : nat -> nat) i := match i with O => O | S j => S (f j) end.
Fixpoint rename_term (f : nat -> nat) t :=
  match t with
  | Var i => Var (f i)
  | Lit w s z => Lit w s z
  | Call d ts => Call d (map (rename_term f) ts)
  | Prim op w s ts => Prim op w s (map (rename_term f) ts)
  | Proj ty i u => Proj ty i (rename_term f u)
  | Elem ty u i => Elem ty (rename_term f u) (rename_term f i)
  | FLit fmt z => FLit fmt z
  | FPrim op ty ts => FPrim op ty (map (rename_term f) ts)
  end.
Fixpoint rename_prop (f : nat -> nat) p :=
  match p with
  | PEq ty a b => PEq ty (rename_term f a) (rename_term f b)
  | PAll ty q => PAll ty (rename_prop (under_binder f) q)
  | PEx ty q => PEx ty (rename_prop (under_binder f) q)
  | PImp a b => PImp (rename_prop f a) (rename_prop f b)
  | PAnd a b => PAnd (rename_prop f a) (rename_prop f b)
  | POr a b => POr (rename_prop f a) (rename_prop f b)
  | PFalse => PFalse
  end.
Section Meaning.
Context (Abs : Type) (I : interp Abs).
Definition same_slots n (f : nat -> nat) (a b : list (val Abs)) :=
  forall i, i < n -> nth_error a i = nth_error b (f i).
Lemma same_slots_nth : forall n f a b i,
  same_slots n f a b -> i < n -> nth i a (@dflt Abs) = nth (f i) b (@dflt Abs).
Proof.
  intros n f a b i H B. specialize (H i B).
  destruct (nth_error a i) as [v|] eqn:A.
  - symmetry in H. rewrite (nth_error_nth _ _ _ A), (nth_error_nth _ _ _ H). reflexivity.
  - symmetry in H. apply nth_error_None in A. apply nth_error_None in H. now rewrite !nth_overflow by assumption.
Qed.
Lemma same_slots_under : forall n f a b v,
  same_slots n f a b -> same_slots (S n) (under_binder f) (v::a) (v::b).
Proof. intros n f a b v E [|i] B; simpl; auto. apply E. lia. Qed.
Lemma same_slots_append : forall n a extra,
  n <= List.length a -> same_slots n (fun i => i) a (a ++ extra).
Proof. intros n a extra H i B. rewrite nth_error_app1 by lia. reflexivity. Qed.
Lemma same_slots_move_suffix : forall n m (a b : list (val Abs)),
  List.length a = n -> List.length b = m ->
  same_slots (n+m) (fun i => if i <? n then m+i else i-n) (a++b) (b++a).
Proof.
  intros n m a b A B i H. destruct (i <? n) eqn:E.
  - apply Nat.ltb_lt in E. rewrite nth_error_app1 by lia.
    rewrite nth_error_app2 by lia. replace (m+i-List.length b) with i by lia. reflexivity.
  - apply Nat.ltb_ge in E. rewrite nth_error_app2 by lia.
    rewrite nth_error_app1 by lia. now rewrite A.
Qed.
Lemma map_scoped_equal : forall n f a b ts,
  same_slots n f a b ->
  Forall (fun t => scoped_term n t = true -> eval Abs I a t = eval Abs I b (rename_term f t)) ts ->
  forallb (scoped_term n) ts = true ->
  map (eval Abs I a) ts = map (eval Abs I b) (map (rename_term f) ts).
Proof.
  intros n f a b ts E H. induction H as [|t ts T Rest IH]; simpl; intro B; [reflexivity|].
  apply andb_true_iff in B as [X Y]. rewrite (T X), IH by exact Y. reflexivity.
Qed.
Theorem rename_term_sound : forall t n f a b,
  scoped_term n t = true -> same_slots n f a b ->
  eval Abs I a t = eval Abs I b (rename_term f t).
Proof.
  induction t using term_ind'; intros n f a b Scope Slots; simpl in *; try reflexivity.
  - apply Nat.ltb_lt in Scope. eapply same_slots_nth; eauto.
  - f_equal. eapply map_scoped_equal; [exact Slots| |exact Scope].
    eapply Forall_impl; [|exact H]. intros x X W. eapply X; eauto.
  - f_equal. eapply map_scoped_equal; [exact Slots| |exact Scope].
    eapply Forall_impl; [|exact H]. intros x X W. eapply X; eauto.
  - f_equal. eapply IHt; eauto.
  - apply andb_true_iff in Scope as [A B]. f_equal; eauto.
  - f_equal. eapply map_scoped_equal; [exact Slots| |exact Scope].
    eapply Forall_impl; [|exact H]. intros x X W. eapply X; eauto.
Qed.
Theorem rename_prop_sound : forall p n f a b,
  scoped_prop n p = true -> same_slots n f a b ->
  (holds Abs I a p <-> holds Abs I b (rename_prop f p)).
Proof.
  induction p; intros n f a b Scope Slots; simpl in *; try tauto.
  - apply andb_true_iff in Scope as [X Y].
    rewrite (rename_term_sound _ _ _ _ _ X Slots), (rename_term_sound _ _ _ _ _ Y Slots). reflexivity.
  - split; intros H v V; [apply (proj1 (IHp _ _ _ _ Scope (same_slots_under _ _ _ _ v Slots)))|
      apply (proj2 (IHp _ _ _ _ Scope (same_slots_under _ _ _ _ v Slots)))]; auto.
  - split; intros [v [V H]]; exists v; split; auto;
      [apply (proj1 (IHp _ _ _ _ Scope (same_slots_under _ _ _ _ v Slots)))|
       apply (proj2 (IHp _ _ _ _ Scope (same_slots_under _ _ _ _ v Slots)))]; assumption.
  - apply andb_true_iff in Scope as [X Y]. rewrite (IHp1 _ _ _ _ X Slots), (IHp2 _ _ _ _ Y Slots). tauto.
  - apply andb_true_iff in Scope as [X Y]. rewrite (IHp1 _ _ _ _ X Slots), (IHp2 _ _ _ _ Y Slots). tauto.
  - apply andb_true_iff in Scope as [X Y]. rewrite (IHp1 _ _ _ _ X Slots), (IHp2 _ _ _ _ Y Slots). tauto.
Qed.
Lemma rename_term_identity : forall t, rename_term (fun i => i) t = t.
Proof.
  induction t using term_ind'; simpl; try reflexivity; try (f_equal; auto).
  all: f_equal; induction H; simpl; congruence.
Qed.
Lemma rename_term_ext : forall t f g, (forall i, f i = g i) -> rename_term f t = rename_term g t.
Proof.
  induction t using term_ind'; intros f g E; simpl; try reflexivity; try (f_equal; auto).
  all: induction H; simpl; f_equal; auto.
Qed.
Lemma rename_prop_ext : forall p f g, (forall i, f i = g i) -> rename_prop f p = rename_prop g p.
Proof.
  induction p; intros f g E; simpl; try reflexivity; f_equal; eauto using rename_term_ext.
  all: apply IHp; intros [|i]; simpl; auto.
Qed.
Lemma rename_prop_identity : forall p, rename_prop (fun i => i) p = p.
Proof.
  induction p; simpl; try reflexivity; try (f_equal; auto using rename_term_identity).
  all: f_equal; rewrite <- IHp at 2; apply rename_prop_ext; intros [|i]; reflexivity.
Qed.
Theorem eval_append_scoped : forall n t a extra,
  scoped_term n t = true -> n <= List.length a -> eval Abs I (a++extra) t = eval Abs I a t.
Proof.
  intros. symmetry. rewrite <- (rename_term_identity t) at 2.
  eapply rename_term_sound; [exact H|now apply same_slots_append].
Qed.
Theorem holds_append_scoped : forall n p a extra,
  scoped_prop n p = true -> n <= List.length a ->
  (holds Abs I (a++extra) p <-> holds Abs I a p).
Proof.
  intros. symmetry. rewrite <- (rename_prop_identity p) at 2.
  eapply rename_prop_sound; [exact H|now apply same_slots_append].
Qed.
End Meaning.
End CompilationScopedLogic.
