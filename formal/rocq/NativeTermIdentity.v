(* Equality of the concrete ordering is equality of represented terms.
   The type spelling theorem handles every byte of a nominal identity,
   including separators, NUL and non-ASCII bytes. No additional equality
   predicate is needed to disambiguate a comparator-equivalent key. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import Syntax Normalize NativeTermOrder NativeTypeSpelling.
Import ListNotations.
Local Open Scope nat_scope.

Lemma comparator_lex_equal : forall a b, lex a b = Eq <-> a=Eq /\ b=Eq.
Proof. destruct a,b; simpl; split; intuition discriminate. Qed.
Lemma comparator_signed_equal : forall a b, bcmp a b = Eq -> a=b.
Proof. destruct a,b; simpl; congruence. Qed.
Lemma comparator_op_equal : forall a b, op_rank a = op_rank b -> a=b.
Proof. destruct a,b; simpl; congruence. Qed.
Lemma comparator_fop_equal : forall a b, fop_rank a = fop_rank b -> a=b.
Proof. destruct a,b; simpl; congruence. Qed.
Lemma comparator_fmt_equal : forall a b, fmt_rank a = fmt_rank b -> a=b.
Proof. destruct a,b; simpl; congruence. Qed.
Theorem comparator_type_equal : forall a b, type_order_cmp a b = Eq <-> a=b.
Proof.
  intros a b; split.
  - unfold type_order_cmp. intro E. apply String.compare_eq_iff in E. now apply type_order_key_injective.
  - intros ->. unfold type_order_cmp.
    induction (type_order_key b) as [|a rest IH]; cbn [String.compare]; [reflexivity|].
    assert (C : Ascii.compare a a = Eq).
    { unfold Ascii.compare. apply N.compare_refl. }
    now rewrite C, IH.
Qed.
Definition term_equal_order (a : term) := forall b, tcmp a b = Eq -> a=b.
Lemma comparator_arguments_equal : forall xs,
  Forall term_equal_order xs -> forall ys, lcmp xs ys = Eq -> xs=ys.
Proof.
  intros xs H. induction H as [|x xs X H IH]; intros [|y ys] E; cbn [lcmp] in E;
    try discriminate; try reflexivity.
  apply comparator_lex_equal in E as [Head Tail]. unfold term_equal_order in X.
  rewrite (X y Head), (IH ys Tail). reflexivity.
Qed.
Theorem comparator_term_equal : forall a, term_equal_order a.
Proof.
  induction a as [i|w s z|d ts H|o w s ts H|D i u IH|D u x IHu IHx|F z|o T ts H]
    using term_ind'; unfold term_equal_order in *;
    intros b E; destruct b as [j|w' s' z'|d' us|o' w' s' us|D' j u'|D' u' x'|F' z'|o' T' us];
    cbn [tcmp rank] in E; try discriminate.
  - apply Nat.compare_eq_iff in E. congruence.
  - repeat rewrite comparator_lex_equal in E. destruct E as [W [S Z]].
    apply Nat.compare_eq_iff in W. apply comparator_signed_equal in S. apply Z.compare_eq_iff in Z. congruence.
  - change (lex (Nat.compare d d') (lcmp ts us) = Eq) in E.
    apply comparator_lex_equal in E as [D Args]. apply Nat.compare_eq_iff in D.
    pose proof (comparator_arguments_equal ts H us Args). congruence.
  - change (lex (Nat.compare (op_rank o) (op_rank o'))
      (lex (Nat.compare w w') (lex (bcmp s s') (lcmp ts us))) = Eq) in E.
    repeat rewrite comparator_lex_equal in E. destruct E as [O [W [S Args]]].
    apply Nat.compare_eq_iff in O,W. apply comparator_op_equal in O.
    apply comparator_signed_equal in S. pose proof (comparator_arguments_equal ts H us Args). congruence.
  - repeat rewrite comparator_lex_equal in E. destruct E as [D0 [J U]].
    apply comparator_type_equal in D0. apply Nat.compare_eq_iff in J. apply IH in U. congruence.
  - repeat rewrite comparator_lex_equal in E. destruct E as [D0 [U X]].
    apply comparator_type_equal in D0. apply IHu in U. apply IHx in X. congruence.
  - apply comparator_lex_equal in E as [F0 Z]. apply Nat.compare_eq_iff in F0.
    apply comparator_fmt_equal in F0. apply Z.compare_eq_iff in Z. congruence.
  - change (lex (Nat.compare (fop_rank o) (fop_rank o')) (lex (type_order_cmp T T') (lcmp ts us)) = Eq) in E.
    repeat rewrite comparator_lex_equal in E. destruct E as [O [T0 Args]].
    apply Nat.compare_eq_iff in O. apply comparator_fop_equal in O. apply comparator_type_equal in T0.
    pose proof (comparator_arguments_equal ts H us Args). congruence.
Qed.
Theorem term_compare_equal_exact : forall a b, tcmp a b = Eq <-> a=b.
Proof. intros a b. split; [apply comparator_term_equal|intros ->; apply term_compare_self]. Qed.
Theorem arguments_compare_equal_exact : forall a b, lcmp a b = Eq <-> a=b.
Proof.
  intros a b. split.
  - apply comparator_arguments_equal. apply Forall_forall. intros; apply comparator_term_equal.
  - intros ->. induction b; cbn [lcmp]; [reflexivity|now rewrite term_compare_self, IHb].
Qed.
Theorem degree_compare_equal_exact : forall a b, degree_order a b = Eq <-> a=b.
Proof.
  intros a b. unfold degree_order. rewrite comparator_lex_equal, Nat.compare_eq_iff, arguments_compare_equal_exact.
  split; [tauto|intros ->; auto].
Qed.
Theorem term_order_code_injective : forall a b, term_order_code a = term_order_code b -> a=b.
Proof. intros a b E. apply term_compare_equal_exact, term_compare_equivalence. exact E. Qed.
Theorem degree_order_code_injective : forall a b, degree_order_code a = degree_order_code b -> a=b.
Proof. intros a b E. apply degree_compare_equal_exact, degree_order_equivalence. exact E. Qed.
Theorem degree_order_total : forall a b, a=b \/ degree_order a b = Lt \/ degree_order b a = Lt.
Proof.
  intros a b. destruct (degree_order a b) eqn:E.
  - left. now apply degree_compare_equal_exact.
  - right; now left.
  - right; right. rewrite degree_order_reverse, E. reflexivity.
Qed.

Example type_integer_prefix_distinct : type_order_cmp (TInt 1 true) (TInt 16 true) = Lt.
Proof. vm_compute. reflexivity. Qed.
Example type_identity_delimiter_distinct :
  tcmp (Proj (TValue "a];"%string [TInt 16 true]) 0 (Var 0))
       (Proj (TValue "a"%string [TInt 16 true]) 0 (Var 0)) <> Eq.
Proof. vm_compute. discriminate. Qed.

Lemma term_eqb_reflexive : forall t, term_eqb t t = true.
Proof.
  induction t as [i|w s v|d ts H|o w s ts H|D i t IHt|D t u IHt1 IHt2|Fl bits|fo Tf tsf H] using term_ind'; cbn [term_eqb];
    rewrite ?Nat.eqb_refl, ?Bool.eqb_reflx, ?Z.eqb_refl, ?ty_eqb_refl;
    try reflexivity.
  - induction H; cbn; [reflexivity|now rewrite H, IHForall].
  - assert (E : op_eqb o o = true) by (destruct o; reflexivity).
    rewrite E. cbn. induction H; cbn; [reflexivity|now rewrite H, IHForall].
  - now rewrite IHt.
  - now rewrite IHt1, IHt2.
  - destruct Fl; reflexivity.
  - assert (E : fop_eqb fo fo = true) by (destruct fo; reflexivity).
    rewrite E. cbn. induction H; cbn; [reflexivity|now rewrite H, IHForall].
Qed.
Lemma prop_eqb_reflexive : forall p, prop_eqb p p = true.
Proof.
  induction p; cbn [prop_eqb]; rewrite ?ty_eqb_refl, ?term_eqb_reflexive, ?IHp, ?IHp1, ?IHp2; reflexivity.
Qed.
Theorem term_eqb_exact : forall a b, term_eqb a b = true <-> a=b.
Proof. split; [apply term_eqb_eq|intros ->; apply term_eqb_reflexive]. Qed.
Theorem prop_eqb_exact : forall a b, prop_eqb a b = true <-> a=b.
Proof. split; [apply prop_eqb_eq|intros ->; apply prop_eqb_reflexive]. Qed.
Theorem type_eqb_exact : forall a b, ty_eqb a b = true <-> a=b.
Proof. split; [apply ty_eqb_eq|intros ->; apply ty_eqb_refl]. Qed.
Theorem comparator_matches_term_equality : forall a b, tcmp a b = Eq <-> term_eqb a b = true.
Proof. intros. rewrite term_compare_equal_exact, term_eqb_exact. reflexivity. Qed.
