(* The native TypedTermOrder compares width, enum signedness, and then term
   order. Instantiate the ordered-tree theorems with this concrete order;
   a generic comparator law is not a premise of the Builder cache results. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Normalize Linear NativeTermOrder NativeTermIdentity
  NativeOrderedTable NativeOrderedSearch NativeOrderedBalance NativeContainers
  NativeBuilderRegistration NativeMapOrder.
Import ListNotations.
Local Open Scope nat_scope.
Definition typed_key := (nat * bool * term)%type.
Definition typed_compare (a b : typed_key) : comparison :=
  let '(w,s,t) := a in let '(w',s',t') := b in
  lex (Nat.compare w w') (lex (bcmp s s') (tcmp t t')).
Definition typed_code (a : typed_key) : list Z :=
  let '(w,s,t) := a in Z.of_nat w :: signed_order_code s :: term_order_code t.
Theorem typed_compare_code : forall a b, typed_compare a b = order_code_cmp (typed_code a) (typed_code b).
Proof.
  intros [[w s] t] [[w' s'] t']. cbn [typed_compare typed_code order_code_cmp].
  rewrite Nat2Z.inj_compare, signed_code_exact, <- term_order_code_exact. reflexivity.
Qed.
Theorem typed_compare_equal : forall a b, typed_compare a b = Eq <-> a=b.
Proof.
  intros a b. split.
  - destruct a as [[w s] t], b as [[w' s'] t']. cbn [typed_compare]. intro E. apply comparator_lex_equal in E as [W E]. apply comparator_lex_equal in E as [S T].
    apply Nat.compare_eq_iff in W. apply comparator_signed_equal in S. apply term_compare_equal_exact in T. congruence.
  - intros ->. rewrite typed_compare_code. apply order_code_cmp_self.
Qed.
Theorem typed_compare_reverse : forall a b, typed_compare a b = Gt -> typed_compare b a = Lt.
Proof. intros a b E. rewrite !typed_compare_code in *. rewrite order_code_cmp_reverse in E. destruct (order_code_cmp (typed_code b) (typed_code a)); congruence. Qed.
Theorem typed_compare_trans : forall a b c, typed_compare a b = Lt -> typed_compare b c = Lt -> typed_compare a c = Lt.
Proof. intros. rewrite !typed_compare_code in *. eapply order_code_cmp_trans; eauto. Qed.
Lemma typed_key_test : forall w s t w' s' t',
  key_eqb w s t w' s' t' = true <-> (w,s,t)=(w',s',t').
Proof.
  intros. unfold key_eqb. rewrite !andb_true_iff, Nat.eqb_eq, term_eqb_exact.
  split.
  - intros [[W S] T]. apply Bool.eqb_prop in S. congruence.
  - intro E. inversion E; subst. repeat split; auto using Bool.eqb_reflx.
Qed.
Definition typed_entries {A} (rows : list (nat*bool*term*A)) : list (typed_key*A) :=
  map (fun '(w,s,t,v) => ((w,s,t),v)) rows.
Lemma typed_list_lookup {A} : forall rows w s t,
  @ordered_find typed_key typed_compare A (w,s,t) (typed_entries rows) =
  (fix get (rs : list (nat*bool*term*A)) : option A :=
    match rs with [] => None | (w',s',t',v)::xs => if key_eqb w s t w' s' t' then Some v else get xs end) rows.
Proof.
  induction rows as [|[[[w' s'] t'] v] rows IH]; intros w s t; [reflexivity|].
  cbn [typed_entries map ordered_find]. destruct (typed_compare (w,s,t) (w',s',t')) eqn:C.
  - apply typed_compare_equal in C. assert (B : key_eqb w s t w' s' t' = true) by (apply typed_key_test; exact C). now rewrite B.
  - assert (B : key_eqb w s t w' s' t' = false).
    { destruct (key_eqb w s t w' s' t') eqn:B; [|reflexivity]. apply typed_key_test, typed_compare_equal in B. congruence. }
    now rewrite B, IH.
  - assert (B : key_eqb w s t w' s' t' = false).
    { destruct (key_eqb w s t w' s' t') eqn:B; [|reflexivity]. apply typed_key_test, typed_compare_equal in B. congruence. }
    now rewrite B, IH.
Qed.
Definition typed_ordered {A} (t : ordered_tree (typed_key*A)) := @table_ordered typed_key A typed_compare t.
Definition typed_lookup {A} (t : ordered_tree (typed_key*A)) k := @tree_find typed_key A typed_compare k t.
Definition typed_insert {A} (t : ordered_tree (typed_key*A)) k v := fst (@tree_insert typed_key A typed_compare k v t).
Theorem typed_lookup_rows : forall A (t : ordered_tree (typed_key*A)) k,
  typed_ordered t -> typed_lookup t k = @ordered_find typed_key typed_compare A k (tree_rows t).
Proof. intros. unfold typed_lookup. eapply tree_find_rows; eauto using typed_compare_equal, typed_compare_reverse, typed_compare_trans. Qed.
Theorem typed_insert_ordered : forall A (t : ordered_tree (typed_key*A)) k v,
  typed_ordered t -> typed_ordered (typed_insert t k v).
Proof. intros. unfold typed_insert, typed_ordered in *. eapply tree_insert_ordered; eauto using typed_compare_equal, typed_compare_reverse, typed_compare_trans. Qed.
Lemma typed_insert_rows : forall A (t : ordered_tree (typed_key*A)) k v,
  typed_ordered t -> tree_rows (typed_insert t k v) =
    match @ordered_find typed_key typed_compare A k (tree_rows t) with Some _ => tree_rows t
      | None => @ordered_put typed_key typed_compare A k v (tree_rows t) end.
Proof. intros. unfold typed_insert. eapply tree_insert_map_refines; eauto using typed_compare_equal, typed_compare_reverse, typed_compare_trans. Qed.
Theorem typed_insert_same : forall A (t : ordered_tree (typed_key*A)) k v,
  typed_ordered t -> typed_lookup (typed_insert t k v) k =
    match typed_lookup t k with Some old => Some old | None => Some v end.
Proof.
  intros A t k v O. rewrite typed_lookup_rows by (apply typed_insert_ordered; exact O).
  rewrite typed_insert_rows, typed_lookup_rows by exact O.
  destruct (@ordered_find typed_key typed_compare A k (tree_rows t)) eqn:F; [try reflexivity; exact F|].
  eapply ordered_find_put_same; exact typed_compare_equal.
Qed.
Theorem typed_insert_other : forall A (t : ordered_tree (typed_key*A)) k q v,
  typed_ordered t -> q<>k -> typed_lookup (typed_insert t k v) q = typed_lookup t q.
Proof.
  intros A t k q v O N. rewrite typed_lookup_rows by (apply typed_insert_ordered; exact O).
  rewrite typed_insert_rows, typed_lookup_rows by exact O.
  destruct (@ordered_find typed_key typed_compare A k (tree_rows t)); [reflexivity|].
  eapply ordered_find_put_other; eauto using typed_compare_equal.
Qed.
Theorem typed_insert_balanced : forall A (t : ordered_tree (typed_key*A)) k v,
  avl_balanced t -> avl_balanced (typed_insert t k v).
Proof. intros. unfold typed_insert. exact (proj1 (@tree_insert_avl typed_key A typed_compare k v t H)). Qed.

(* Concrete cache relation: tree iteration order need not equal insertion
   order, but every lookup must agree. In particular variable IDs remain
   append-order indices, not ranks in the balanced tree. *)
Definition variable_table_agrees (s : state) (t : ordered_tree (typed_key*nat)) :=
  typed_ordered t /\ forall w sign term, typed_lookup t (w,sign,term) = find_var (svarmap s) w sign term.
Definition value_table_agrees (s : state) (t : ordered_tree (typed_key*expr)) :=
  typed_ordered t /\ forall w sign term, typed_lookup t (w,sign,term) = find_value (svalues s) w sign term.
Definition division_table_agrees (s : state) (t : ordered_tree (typed_key*bool)) :=
  typed_ordered t /\ forall w sign term,
    (match typed_lookup t (w,sign,term) with Some _ => true | None => false end) = mem_div (sdivs s) w sign term.
Definition range_table_agrees (s : state) (t : ordered_tree (nat*(Z*Z))) :=
  @table_ordered nat (Z*Z) Nat.compare t /\ forall i, @tree_find nat (Z*Z) Nat.compare i t = find_range (sranges s) i.
Lemma varmap_append_other : forall rows w sign t i w' sign' t',
  (w',sign',t')<>(w,sign,t) ->
  find_var (rows++[(w,sign,t,i)]) w' sign' t' = find_var rows w' sign' t'.
Proof.
  induction rows as [|[[[a b] c] n] rows IH]; intros w sign t i w' sign' t' N; cbn [app find_var].
  - destruct (key_eqb w' sign' t' w sign t) eqn:E; [apply typed_key_test in E; contradiction|reflexivity].
  - destruct (key_eqb w' sign' t' a b c); [reflexivity|now apply IH].
Qed.
Definition register_variable_table s t w sign term : option (state * ordered_tree (typed_key*nat) * nat) :=
  match native_register_value s w sign term with
  | None => None
  | Some (next,i) => Some (next,typed_insert t (w,sign,term) i,i) end.
Theorem register_variable_table_exact : forall s t w sign term s' t' i,
  variable_table_agrees s t -> register_variable_table s t w sign term = Some (s',t',i) ->
  variable_table_agrees s' t' /\ native_register_value s w sign term = Some (s',i) /\
  typed_lookup t' (w,sign,term) = Some i.
Proof.
  intros s t w sign term s' t' i [O Lookup] E. unfold register_variable_table in E.
  destruct (native_register_value s w sign term) as [[next j]|] eqn:R; [|discriminate].
  inversion E; subst s' t' i; clear E. split; [|split; [exact R|]].
  - split; [apply typed_insert_ordered; exact O|]. intros w' sign' t'.
    unfold native_register_value in R. destruct (find_var (svarmap s) w sign term) as [old|] eqn:F.
    + inversion R; subst next j. pose proof (Lookup w sign term) as Hit. rewrite F in Hit.
      assert (Flag : snd (@tree_insert typed_key nat typed_compare (w,sign,term) old t) = false).
      { rewrite insert_flag_exact. unfold typed_lookup in Hit. now rewrite Hit. }
      unfold typed_insert. rewrite insert_hit_unchanged by exact Flag. apply Lookup.
    + destruct (native_append_variable s (mkV RValue w sign term (enone 0%Z))) as [[u idx]|] eqn:A; [|discriminate].
      apply append_variable_exact in A as [_ [-> _]]. inversion R; subst next j.
      cbn [with_varmap with_var svarmap].
      destruct (typed_compare (w',sign',t') (w,sign,term)) eqn:C.
      * apply typed_compare_equal in C. inversion C; subst w' sign' t'.
        rewrite typed_insert_same, Lookup,F by exact O. symmetry. now apply varmap_find_append.
      * assert (N : (w',sign',t')<>(w,sign,term)) by (intro H; apply typed_compare_equal in H; congruence).
        rewrite typed_insert_other by assumption. rewrite Lookup. symmetry. now apply varmap_append_other.
      * assert (N : (w',sign',t')<>(w,sign,term)) by (intro H; apply typed_compare_equal in H; congruence).
        rewrite typed_insert_other by assumption. rewrite Lookup. symmetry. now apply varmap_append_other.
  - rewrite typed_insert_same, Lookup by exact O. unfold native_register_value in R.
    destruct (find_var (svarmap s) w sign term) as [old|]; [inversion R; reflexivity|reflexivity].
Qed.
