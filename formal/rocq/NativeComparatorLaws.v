(* Order laws of the existing Normalize.tcmp, not a second normalizer.
   Eq here is comparison equivalence: equality of a type's description is
   not silently assumed to imply structural type equality. *)
From Stdlib Require Import List Bool Arith ZArith Lia NArith String Ascii.
From CppL Require Import Syntax Normalize NativeContainers NativeTypeKey Linear NativeBuilderRegistration.
Import ListNotations.

(* Composing comparisons along a chain: equality permits substitution;
   like strict directions compose. Mixed strict directions say nothing. *)
Definition cmp_chain (ab bc ac : comparison) : Prop :=
  match ab, bc with
  | Eq, _ => ac = bc
  | _, Eq => ac = ab
  | Lt, Lt => ac = Lt
  | Gt, Gt => ac = Gt
  | _, _ => True
  end.
Definition chain_at {A} (cmp : A -> A -> comparison) (a : A) :=
  forall b c, cmp_chain (cmp a b) (cmp b c) (cmp a c).
Definition reverse_at {A} (cmp : A -> A -> comparison) (a : A) :=
  forall b, cmp a b = CompOpp (cmp b a).
Definition comparator_chain {A} (cmp : A -> A -> comparison) := forall a, chain_at cmp a.

Lemma lex_chain_primary : forall a b c x y z,
  cmp_chain a b c -> (a = Eq -> b = Eq -> cmp_chain x y z) ->
  cmp_chain (lex a x) (lex b y) (lex c z).
Proof.
  intros [] [] [] [] [] [] H I; cbn [cmp_chain lex] in *;
    try (specialize (I eq_refl eq_refl)); intuition discriminate.
Qed.
Lemma lex_chain : forall a b c x y z,
  cmp_chain a b c -> cmp_chain x y z ->
  cmp_chain (lex a x) (lex b y) (lex c z).
Proof. intros. apply lex_chain_primary; auto. Qed.
Lemma lex_reverse : forall a b, CompOpp (lex a b) = lex (CompOpp a) (CompOpp b).
Proof. intros [] []; reflexivity. Qed.
Lemma nat_chain : comparator_chain Nat.compare.
Proof.
  intros a b c. destruct (Nat.compare_spec a b), (Nat.compare_spec b c),
    (Nat.compare_spec a c); cbn [cmp_chain]; try reflexivity; try exact I; lia.
Qed.
Lemma z_chain : comparator_chain Z.compare.
Proof.
  intros a b c. destruct (Z.compare_spec a b), (Z.compare_spec b c),
    (Z.compare_spec a c); cbn [cmp_chain]; try reflexivity; try exact I; lia.
Qed.
Lemma n_chain : comparator_chain N.compare.
Proof.
  intros a b c. destruct (N.compare_spec a b), (N.compare_spec b c),
    (N.compare_spec a c); cbn [cmp_chain]; try reflexivity; try exact I; lia.
Qed.
Lemma b_chain : comparator_chain bcmp.
Proof. intros [] [] []; cbn [cmp_chain bcmp]; auto. Qed.
Lemma string_chain : comparator_chain String.compare.
Proof.
  intros a. induction a as [|a a' IH]; intros [|b b'] [|c c']; cbn [String.compare];
    try (solve [cbn [cmp_chain]; auto]).
  - destruct (Ascii.compare b c), (String.compare b' c'); cbn [cmp_chain]; auto.
  - destruct (Ascii.compare a b), (String.compare a' b'); cbn [cmp_chain]; auto.
  - pose proof (n_chain (N_of_ascii a) (N_of_ascii b) (N_of_ascii c)) as H.
    change (cmp_chain (Ascii.compare a b) (Ascii.compare b c) (Ascii.compare a c)) in H.
    specialize (IH b' c').
    destruct (Ascii.compare a b), (Ascii.compare b c), (Ascii.compare a c);
      cbn [cmp_chain] in H; try discriminate; try exact IH;
      destruct (String.compare a' b'), (String.compare b' c'), (String.compare a' c');
      cbn [cmp_chain] in *; auto; congruence.
Qed.
Lemma type_key_chain : comparator_chain type_order_cmp.
Proof. intros a b c. unfold type_order_cmp. apply string_chain. Qed.
Lemma type_key_reverse : forall a, reverse_at type_order_cmp a.
Proof. intros a b. unfold type_order_cmp. apply String.compare_antisym. Qed.
Lemma type_key_equivalence : forall a b,
  type_order_cmp a b = Eq <-> type_order_key a = type_order_key b.
Proof.
  intros a b. unfold type_order_cmp. split; [apply String.compare_eq_iff|].
  intros E. rewrite E. pose proof (String.compare_antisym (type_order_key b) (type_order_key b)) as H.
  destruct (String.compare (type_order_key b) (type_order_key b)); [reflexivity|discriminate|discriminate].
Qed.

Definition vector_cmp {A} (cmp : A -> A -> comparison) : list A -> list A -> comparison :=
  fix go (xs ys : list A) {struct xs} : comparison :=
    match xs, ys with
    | [], [] => Eq | [], _ => Lt | _, [] => Gt
    | x :: xt, y :: yt => lex (cmp x y) (go xt yt)
    end.
Lemma vector_chain : forall A (cmp : A -> A -> comparison) xs,
  Forall (chain_at cmp) xs -> chain_at (vector_cmp cmp) xs.
Proof.
  intros A cmp xs H. induction H as [|x xs X Xs IH]; intros [|b bs] [|c cs];
    cbn [vector_cmp]; try (solve [cbn [cmp_chain]; auto]).
  - destruct (lex (cmp b c) (vector_cmp cmp bs cs)); cbn [cmp_chain]; auto.
  - destruct (lex (cmp x b) (vector_cmp cmp xs bs)); cbn [cmp_chain]; auto.
  - apply lex_chain; [apply X|apply IH].
Qed.
Lemma vector_reverse : forall A (cmp : A -> A -> comparison) xs,
  Forall (reverse_at cmp) xs -> reverse_at (vector_cmp cmp) xs.
Proof.
  intros A cmp xs H. induction H as [|x xs X Xs IH]; intros [|b bs];
    cbn [vector_cmp]; try reflexivity.
  rewrite lex_reverse, <- (X b), <- (IH bs). reflexivity.
Qed.
Lemma vector_eq : forall A (cmp : A -> A -> comparison) xs ys,
  vector_cmp cmp xs ys = Eq ->
  Forall2 (fun a b => cmp a b = Eq) xs ys.
Proof.
  intros A cmp xs. induction xs as [|a xs IH]; intros [|b ys] E; cbn [vector_cmp] in E;
    try discriminate; [constructor|].
  destruct (cmp a b) eqn:C; cbn [lex] in E; try discriminate.
  constructor; [exact C|now apply IH].
Qed.
Lemma tcmp_rank_prefix : forall a b,
  lex (Nat.compare (rank a) (rank b)) (tcmp a b) = tcmp a b.
Proof. intros a b. destruct a,b; reflexivity. Qed.
Lemma tcmp_chain_same_rank : forall a b c,
  (rank a = rank b -> rank b = rank c -> cmp_chain (tcmp a b) (tcmp b c) (tcmp a c)) ->
  cmp_chain (tcmp a b) (tcmp b c) (tcmp a c).
Proof.
  intros a b c H. rewrite <- (tcmp_rank_prefix a b), <- (tcmp_rank_prefix b c), <- (tcmp_rank_prefix a c).
  apply lex_chain_primary; [apply nat_chain|]. intros E F.
  apply Nat.compare_eq_iff in E,F. auto.
Qed.

(* The locally recursive list comparator in Normalize.tcmp has exactly the
   same fixpoint equations as vector_cmp. Keep the recursive hypotheses
   restricted to the children of the left term. *)
Theorem term_comparison_chain : comparator_chain tcmp.
Proof.
  unfold comparator_chain. apply term_ind'; unfold chain_at in *;
    intros; apply tcmp_chain_same_rank; intros R S;
    match goal with |- cmp_chain (tcmp _ ?b) (tcmp ?b ?c) _ => destruct b,c end;
    cbn [rank] in R,S; try discriminate; cbn [tcmp];
    repeat apply lex_chain; try apply nat_chain; try apply z_chain;
    try apply b_chain; try apply type_key_chain; try solve [eauto].
  all: apply vector_chain; assumption.
Qed.
Lemma nat_reverse : forall a, reverse_at Nat.compare a.
Proof. intros a b. destruct (Nat.compare_spec a b), (Nat.compare_spec b a); cbn; try reflexivity; lia. Qed.
Lemma z_reverse : forall a, reverse_at Z.compare a.
Proof. intros a b. destruct (Z.compare_spec a b), (Z.compare_spec b a); cbn; try reflexivity; lia. Qed.
Lemma bool_reverse : forall a, reverse_at bcmp a.
Proof. intros [] []; reflexivity. Qed.
Lemma tcmp_reverse_same_rank : forall a b,
  (rank a = rank b -> tcmp a b = CompOpp (tcmp b a)) ->
  tcmp a b = CompOpp (tcmp b a).
Proof.
  intros a b H. destruct (Nat.eq_dec (rank a) (rank b)) as [E|N]; [auto|].
  assert (A : Nat.compare (rank a) (rank b) <> Eq) by (intro E; apply Nat.compare_eq_iff in E; contradiction).
  rewrite <- (tcmp_rank_prefix a b), <- (tcmp_rank_prefix b a), lex_reverse.
  rewrite <- (nat_reverse (rank a) (rank b)).
  destruct (Nat.compare (rank a) (rank b)); cbn [lex]; [contradiction|reflexivity|reflexivity].
Qed.
Theorem term_comparison_reverse : forall a, reverse_at tcmp a.
Proof.
  apply term_ind'; unfold reverse_at in *; intros;
    apply tcmp_reverse_same_rank; intro R;
    match goal with |- tcmp _ ?b = _ => destruct b end;
    cbn [rank] in R; try discriminate; cbn [tcmp];
    repeat rewrite lex_reverse; repeat f_equal;
    try apply nat_reverse; try apply z_reverse; try apply bool_reverse;
    try apply type_key_reverse; try solve [eauto].
  all: apply vector_reverse; assumption.
Qed.
Theorem term_comparison_reflexive : forall t, tcmp t t = Eq.
Proof.
  intro t. pose proof (term_comparison_reverse t t) as E.
  destruct (tcmp t t); cbn in E; congruence.
Qed.
Theorem term_comparison_lt_trans : forall a b c,
  tcmp a b = Lt -> tcmp b c = Lt -> tcmp a c = Lt.
Proof. intros a b c E F. pose proof (term_comparison_chain a b c) as C. rewrite E,F in C. exact C. Qed.
Theorem term_comparison_gt_reverse : forall a b,
  tcmp a b = Gt -> tcmp b a = Lt.
Proof. intros a b E. pose proof (term_comparison_reverse a b) as C. rewrite E in C. destruct (tcmp b a); cbn in C; congruence. Qed.
Theorem term_comparison_equiv_left : forall a b c,
  tcmp a b = Eq -> tcmp a c = tcmp b c.
Proof. intros a b c E. pose proof (term_comparison_chain a b c) as C. rewrite E in C. exact C. Qed.
Theorem term_comparison_equiv_right : forall a b c,
  tcmp b c = Eq -> tcmp a b = tcmp a c.
Proof. intros a b c E. pose proof (term_comparison_chain a b c) as C. rewrite E in C. symmetry. destruct (tcmp a b); exact C. Qed.
Theorem term_comparison_equiv_trans : forall a b c,
  tcmp a b = Eq -> tcmp b c = Eq -> tcmp a c = Eq.
Proof. intros a b c E F. rewrite (term_comparison_equiv_left a b c E). exact F. Qed.

(* Native TypedTermOrder first compares the integer annotation, then Term;
   FactorOrder compares degree first and then lexicographic factor vectors. *)
Definition typed_key_cmp (a b : nat * bool * term) : comparison :=
  let '(w,s,t) := a in let '(v,r,u) := b in
  lex (Nat.compare w v) (lex (bcmp s r) (tcmp t u)).
Definition factor_key_cmp (a b : list term) : comparison :=
  lex (Nat.compare (List.length a) (List.length b)) (vector_cmp tcmp a b).
Lemma all_chain_terms : forall xs, Forall (chain_at tcmp) xs.
Proof. induction xs; constructor; auto using term_comparison_chain. Qed.
Lemma all_reverse_terms : forall xs, Forall (reverse_at tcmp) xs.
Proof. induction xs; constructor; auto using term_comparison_reverse. Qed.
Theorem typed_key_chain : comparator_chain typed_key_cmp.
Proof.
  intros [[w s] t] [[v r] u] [[k p] q]. cbn [typed_key_cmp].
  repeat apply lex_chain; [apply nat_chain|apply b_chain|apply term_comparison_chain].
Qed.
Theorem typed_key_reverse : forall a, reverse_at typed_key_cmp a.
Proof.
  intros [[w s] t] [[v r] u]. cbn [typed_key_cmp]. repeat rewrite lex_reverse.
  repeat f_equal; [apply nat_reverse|apply bool_reverse|apply term_comparison_reverse].
Qed.
Theorem factor_key_chain : comparator_chain factor_key_cmp.
Proof. intros a b c. unfold factor_key_cmp. apply lex_chain; [apply nat_chain|apply vector_chain, all_chain_terms]. Qed.
Theorem factor_key_reverse : forall a, reverse_at factor_key_cmp a.
Proof. intros a b. unfold factor_key_cmp. rewrite lex_reverse. f_equal; [apply nat_reverse|apply vector_reverse, all_reverse_terms]. Qed.
Lemma vector_cmp_lcmp : forall xs ys, vector_cmp tcmp xs ys = lcmp xs ys.
Proof. reflexivity. Qed.
Theorem factor_order_exact : forall a b,
  flt a b = true <-> factor_key_cmp a b = Lt.
Proof.
  intros a b. unfold flt, factor_key_cmp. change (vector_cmp tcmp a b) with (lcmp a b).
  destruct (Nat.compare_spec (List.length a) (List.length b)) as [E|L|G].
  - rewrite E, Nat.ltb_irrefl, Nat.eqb_refl. cbn [lex orb andb]. destruct (lcmp a b); cbn; intuition discriminate.
  - assert (B : Nat.ltb (List.length a) (List.length b) = true) by now apply Nat.ltb_lt.
    rewrite B. cbn [lex orb]. intuition.
  - assert (B : Nat.ltb (List.length a) (List.length b) = false) by (apply Nat.ltb_ge; lia).
    assert (C : Nat.eqb (List.length a) (List.length b) = false) by (apply Nat.eqb_neq; lia).
    rewrite B,C. cbn [lex orb andb]. intuition discriminate.
Qed.

Lemma lex_eq_parts : forall a b, lex a b = Eq -> a=Eq /\ b=Eq.
Proof. intros [] [] E; cbn [lex] in E; try discriminate; auto. Qed.
Lemma bcmp_eq : forall a b, bcmp a b = Eq -> a=b.
Proof. intros [] [] E; cbn [bcmp] in E; congruence. Qed.
Lemma op_rank_injective : forall a b, op_rank a = op_rank b -> a=b.
Proof. destruct a,b; cbn [op_rank]; congruence. Qed.
Lemma fop_rank_injective : forall a b, fop_rank a = fop_rank b -> a=b.
Proof. destruct a,b; cbn [fop_rank]; congruence. Qed.
Lemma fmt_rank_injective : forall a b, fmt_rank a = fmt_rank b -> a=b.
Proof. destruct a,b; cbn [fmt_rank]; congruence. Qed.
Theorem type_key_compare_eq : forall a b, type_order_cmp a b = Eq <-> a=b.
Proof.
  intros a b. rewrite type_key_equivalence. split; [apply type_order_key_injective|intros ->; reflexivity].
Qed.
Lemma vector_eq_injective : forall A (cmp : A -> A -> comparison) xs ys,
  Forall (fun a => forall b, cmp a b = Eq -> a=b) xs ->
  vector_cmp cmp xs ys = Eq -> xs=ys.
Proof.
  intros A cmp xs ys H E. apply vector_eq in E. revert H.
  induction E as [|a b xs ys C F IH]; intro H; [reflexivity|].
  inversion H as [|a' xs' Head Tail]; subst. apply Head in C. subst b.
  f_equal. now apply IH.
Qed.
Lemma tcmp_eq_rank : forall a b, tcmp a b = Eq -> rank a = rank b.
Proof.
  intros a b E. rewrite <- (tcmp_rank_prefix a b) in E.
  apply lex_eq_parts in E as [E _]. now apply Nat.compare_eq_iff in E.
Qed.
Theorem term_comparison_eq : forall a b, tcmp a b = Eq <-> a=b.
Proof.
  assert (F : forall a b, tcmp a b = Eq -> a=b).
  { apply (term_ind' (fun a => forall b, tcmp a b = Eq -> a=b)); intros;
      lazymatch goal with H : tcmp ?a ?b = Eq |- _ =>
        pose proof (tcmp_eq_rank a b H) as R; destruct b; cbn [rank] in R; try discriminate;
        cbn [tcmp] in H
      end;
      repeat match goal with H : lex _ _ = Eq |- _ => apply lex_eq_parts in H as [? ?] end;
      repeat match goal with
        | H : Nat.compare _ _ = Eq |- _ => apply Nat.compare_eq_iff in H
        | H : Z.compare _ _ = Eq |- _ => apply Z.compare_eq_iff in H
        | H : bcmp _ _ = Eq |- _ => apply bcmp_eq in H
        | H : type_order_cmp _ _ = Eq |- _ => apply type_key_compare_eq in H
        | H : op_rank _ = op_rank _ |- _ => apply op_rank_injective in H
        | H : fop_rank _ = fop_rank _ |- _ => apply fop_rank_injective in H
        | H : fmt_rank _ = fmt_rank _ |- _ => apply fmt_rank_injective in H
      end; subst; try reflexivity;
      f_equal; eauto using vector_eq_injective. }
  intros a b. split; [apply F|intros ->; apply term_comparison_reflexive].
Qed.
Theorem typed_key_eq : forall a b, typed_key_cmp a b = Eq <-> a=b.
Proof.
  intros [[w s] t] [[v r] u]. split.
  - cbn [typed_key_cmp]. intro E. apply lex_eq_parts in E as [W E].
    apply lex_eq_parts in E as [S T]. apply Nat.compare_eq_iff in W.
    apply bcmp_eq in S. apply term_comparison_eq in T. subst. reflexivity.
  - intro E. inversion E; subst. cbn [typed_key_cmp].
    rewrite Nat.compare_refl, term_comparison_reflexive.
    match goal with |- context [bcmp ?s ?s] => destruct s end; reflexivity.
Qed.
Theorem factor_key_eq : forall a b, factor_key_cmp a b = Eq <-> a=b.
Proof.
  intros a b. split.
  - unfold factor_key_cmp. intro E. apply lex_eq_parts in E as [_ V].
    eapply vector_eq_injective; [|exact V]. clear V. induction a; constructor; auto.
    intros y Y. now apply term_comparison_eq.
  - intros ->. unfold factor_key_cmp. rewrite Nat.compare_refl. cbn [lex].
    induction b; cbn [vector_cmp]; [reflexivity|]. rewrite term_comparison_reflexive. exact IHb.
Qed.
Theorem typed_key_gt_reverse : forall a b, typed_key_cmp a b = Gt -> typed_key_cmp b a = Lt.
Proof.
  intros a b E. pose proof (typed_key_reverse a b) as R. rewrite E in R.
  destruct (typed_key_cmp b a); cbn in R; congruence.
Qed.
Theorem typed_key_lt_trans : forall a b c, typed_key_cmp a b = Lt -> typed_key_cmp b c = Lt -> typed_key_cmp a c = Lt.
Proof. intros a b c E F. pose proof (typed_key_chain a b c) as C. rewrite E,F in C. exact C. Qed.
Theorem factor_key_gt_reverse : forall a b, factor_key_cmp a b = Gt -> factor_key_cmp b a = Lt.
Proof.
  intros a b E. pose proof (factor_key_reverse a b) as R. rewrite E in R.
  destruct (factor_key_cmp b a); cbn in R; congruence.
Qed.
Theorem factor_key_lt_trans : forall a b c, factor_key_cmp a b = Lt -> factor_key_cmp b c = Lt -> factor_key_cmp a c = Lt.
Proof. intros a b c E F. pose proof (factor_key_chain a b c) as C. rewrite E,F in C. exact C. Qed.

(* Concrete instances of the existing lifetime-aware ordered-map model. *)
Definition typed_key := (nat * bool * term)%type.
Theorem typed_map_write_wf : forall V (m : map_state typed_key V) k v,
  @map_wf typed_key typed_key_cmp V m ->
  @map_wf typed_key typed_key_cmp V (@map_write typed_key typed_key_cmp V m k v).
Proof. intros. eapply map_write_wf; eauto using typed_key_eq, typed_key_gt_reverse, typed_key_lt_trans. Qed.
Theorem typed_map_remove_wf : forall V (m : map_state typed_key V) k,
  @map_wf typed_key typed_key_cmp V m ->
  @map_wf typed_key typed_key_cmp V (@map_remove typed_key typed_key_cmp V m k).
Proof. intros. eapply map_remove_wf; eauto. Qed.
Theorem factor_map_write_wf : forall V (m : map_state (list term) V) k v,
  @map_wf (list term) factor_key_cmp V m ->
  @map_wf (list term) factor_key_cmp V (@map_write (list term) factor_key_cmp V m k v).
Proof. intros. eapply map_write_wf; eauto using factor_key_eq, factor_key_gt_reverse, factor_key_lt_trans. Qed.
Theorem factor_map_remove_wf : forall V (m : map_state (list term) V) k,
  @map_wf (list term) factor_key_cmp V m ->
  @map_wf (list term) factor_key_cmp V (@map_remove (list term) factor_key_cmp V m k).
Proof. intros. eapply map_remove_wf; eauto. Qed.

(* The existing reference translator's list lookup and native map lookup
   agree on all keys, not only on a regression table. First occurrence wins
   in this representation, matching the reference's first-hit lookup. *)
Definition typed_key_equal (a b : typed_key) : bool :=
  let '(w,s,t) := a in let '(v,r,u) := b in key_eqb w s t v r u.
Lemma typed_key_equal_exact : forall a b,
  typed_key_equal a b = true <-> a=b.
Proof.
  intros [[w s] t] [[v r] u]. unfold typed_key_equal, key_eqb. split.
  - repeat rewrite andb_true_iff. intros [[W S] T]. apply Nat.eqb_eq in W.
    apply Bool.eqb_prop in S. apply term_eqb_eq in T. subst. reflexivity.
  - intro E. inversion E; subst. now rewrite Nat.eqb_refl, Bool.eqb_reflx, native_term_eqb_refl.
Qed.
Theorem typed_key_compare_lookup : forall a b,
  typed_key_equal a b = match typed_key_cmp a b with Eq => true | _ => false end.
Proof.
  intros a b. destruct (typed_key_cmp a b) eqn:E.
  - apply typed_key_eq in E. now apply typed_key_equal_exact.
  - destruct (typed_key_equal a b) eqn:B; [|reflexivity].
    apply typed_key_equal_exact in B. apply typed_key_eq in B. congruence.
  - destruct (typed_key_equal a b) eqn:B; [|reflexivity].
    apply typed_key_equal_exact in B. apply typed_key_eq in B. congruence.
Qed.
Fixpoint cache_map {V} (xs : list (typed_key * V)) : list (typed_key * V) :=
  match xs with [] => [] | (k,v)::rest => @ordered_put typed_key typed_key_cmp V k v (cache_map rest) end.
Fixpoint cache_lookup {V} (q : typed_key) (xs : list (typed_key * V)) : option V :=
  match xs with [] => None | (k,v)::rest => if typed_key_equal q k then Some v else cache_lookup q rest end.
Theorem cache_map_find : forall V (xs : list (typed_key * V)) q,
  @ordered_find typed_key typed_key_cmp V q (cache_map xs) = cache_lookup q xs.
Proof.
  intros V xs. induction xs as [|[k v] xs IH]; intro q; cbn [cache_map cache_lookup]; [reflexivity|].
  destruct (typed_key_equal q k) eqn:B.
  - apply typed_key_equal_exact in B. subst q. apply ordered_find_put_same. exact typed_key_eq.
  - assert (N : q <> k) by (intro E; apply typed_key_equal_exact in E; congruence).
    rewrite ordered_find_put_other by (try exact typed_key_eq; exact N). apply IH.
Qed.
Theorem cache_map_ordered : forall V (xs : list (typed_key * V)),
  @key_ordered typed_key typed_key_cmp V (cache_map xs).
Proof.
  intros V xs. induction xs as [|[k v] xs IH]; cbn [cache_map]; [constructor|].
  eapply ordered_put_sorted; eauto using typed_key_eq, typed_key_gt_reverse, typed_key_lt_trans.
Qed.
Theorem value_cache_lookup_exact : forall xs w s t,
  @ordered_find typed_key typed_key_cmp expr (w,s,t) (cache_map xs) = find_value xs w s t.
Proof.
  intros xs w s t. rewrite cache_map_find.
  induction xs as [|[[[w' s'] t'] e] xs IH]; cbn [cache_lookup typed_key_equal find_value]; [reflexivity|].
  now rewrite IH.
Qed.
Theorem variable_cache_lookup_exact : forall xs w s t,
  @ordered_find typed_key typed_key_cmp nat (w,s,t) (cache_map xs) = find_var xs w s t.
Proof.
  intros xs w s t. rewrite cache_map_find.
  induction xs as [|[[[w' s'] t'] i] xs IH]; cbn [cache_lookup typed_key_equal find_var]; [reflexivity|].
  now rewrite IH.
Qed.
Definition division_map (xs : list typed_key) : list (typed_key * unit) := cache_map (map (fun k => (k,tt)) xs).
Theorem division_set_lookup_exact : forall xs w s t,
  (match @ordered_find typed_key typed_key_cmp unit (w,s,t) (division_map xs) with Some _ => true | None => false end) =
  mem_div xs w s t.
Proof.
  intros xs w s t. unfold division_map. rewrite cache_map_find.
  induction xs as [|[[w' s'] t'] xs IH]; cbn [map cache_lookup typed_key_equal mem_div]; [reflexivity|].
  destruct (key_eqb w s t w' s' t'); cbn [orb]; auto.
Qed.

(* A successful native try_emplace on an absent key has the same lookup
   effect as appending a new row to the reference cache. *)
Theorem fresh_cache_append_lookup : forall V (xs : list (typed_key * V)) k v q,
  cache_lookup k xs = None ->
  @ordered_find typed_key typed_key_cmp V q (@ordered_put typed_key typed_key_cmp V k v (cache_map xs)) =
  cache_lookup q (xs ++ [(k,v)]).
Proof.
  intros V xs k v q F. destruct (typed_key_equal q k) eqn:B.
  - apply typed_key_equal_exact in B. subst q.
    rewrite ordered_find_put_same by exact typed_key_eq.
    induction xs as [|[key old] xs IH]; cbn [cache_lookup app] in *.
    + assert (E : typed_key_equal k k = true) by (apply typed_key_equal_exact; reflexivity). now rewrite E.
    + destruct (typed_key_equal k key); [discriminate|now apply IH].
  - assert (N : q <> k) by (intro E; apply typed_key_equal_exact in E; congruence).
    rewrite ordered_find_put_other by (try exact typed_key_eq; exact N). rewrite cache_map_find.
    clear F. induction xs as [|[key old] xs IH]; cbn [cache_lookup app]; [now rewrite B|].
    now rewrite IH.
Qed.
