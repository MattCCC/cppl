(* Connect the concrete tree search to the actual recursive Builder model.
   The logical state retains its append-order lists; their table views are
   reconstructed here. Writing from the tail preserves first-hit semantics
   even for malformed duplicate lists. The C++ Builder keeps its tables
   incrementally; this model does not yet prove that persistent representation. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Linear NativeContainers NativeOrderedTable
  NativeOrderedBalance NativeTypedTables NativeMapOrder.
Import ListNotations.
Local Open Scope nat_scope.

Section RowView.
Context {K V : Type}.
Variable cmp : K -> K -> comparison.
Hypothesis cmp_eq : forall a b, cmp a b = Eq <-> a=b.
Hypothesis cmp_reverse : forall a b, cmp a b = Gt -> cmp b a = Lt.
Hypothesis cmp_trans : forall a b c, cmp a b = Lt -> cmp b c = Lt -> cmp a c = Lt.
Fixpoint rows_tree (rows : list (K*V)) : ordered_tree (K*V) :=
  match rows with
  | [] => OTEmpty
  | (k,v)::rest => @tree_write K V cmp k v (rows_tree rest)
  end.
Lemma rows_tree_ordered : forall rows, @table_ordered K V cmp (rows_tree rows).
Proof.
  induction rows as [|[k v] rest IH].
  - constructor.
  - cbn [rows_tree]. eapply tree_write_ordered; eauto.
Qed.
Lemma rows_tree_balanced : forall rows, avl_balanced (rows_tree rows).
Proof.
  induction rows as [|[k v] rest IH]; [exact I|].
  cbn [rows_tree]. exact (proj1 (@tree_write_avl K V cmp k v (rows_tree rest) IH)).
Qed.
Lemma tree_write_lookup_exact : forall (t : ordered_tree (K*V)) k v q,
  @table_ordered K V cmp t ->
  @tree_find K V cmp q (@tree_write K V cmp k v t) =
  match cmp q k with Eq => Some v | _ => @tree_find K V cmp q t end.
Proof.
  intros t k v q O.
  assert (W : @table_ordered K V cmp (@tree_write K V cmp k v t))
    by (eapply tree_write_ordered; eauto).
  rewrite (@tree_find_rows K V cmp cmp_eq cmp_trans q _ W).
  rewrite (@tree_write_rows K V cmp cmp_eq cmp_reverse cmp_trans k v t O).
  destruct (cmp q k) eqn:C.
  - apply cmp_eq in C. subst q. eapply ordered_find_put_same; exact cmp_eq.
  - assert (N : q<>k) by (intro H; subst q; assert (E:cmp k k=Eq) by (apply cmp_eq; reflexivity); congruence).
    rewrite ordered_find_put_other by (try exact cmp_eq; exact N).
    symmetry. eapply tree_find_rows; eauto.
  - assert (N : q<>k) by (intro H; subst q; assert (E:cmp k k=Eq) by (apply cmp_eq; reflexivity); congruence).
    rewrite ordered_find_put_other by (try exact cmp_eq; exact N).
    symmetry. eapply tree_find_rows; eauto.
Qed.
Theorem rows_tree_lookup : forall rows q,
  @tree_find K V cmp q (rows_tree rows) = @ordered_find K cmp V q rows.
Proof.
  induction rows as [|[k v] rest IH]; intros q; [reflexivity|].
  cbn [rows_tree ordered_find]. rewrite tree_write_lookup_exact by apply rows_tree_ordered.
  destruct (cmp q k); [reflexivity|apply IH|apply IH].
Qed.
End RowView.

Definition typed_rows_find {A} (rows : list (nat*bool*term*A)) w s t :=
  @tree_find typed_key A typed_compare (w,s,t)
    (@rows_tree typed_key A typed_compare (typed_entries rows)).
Lemma typed_rows_find_ordered {A} : forall (rows : list (nat*bool*term*A)),
  @table_ordered typed_key A typed_compare (@rows_tree typed_key A typed_compare (typed_entries rows)).
Proof. intros. eapply rows_tree_ordered; eauto using typed_compare_equal, typed_compare_reverse, typed_compare_trans. Qed.
Theorem typed_rows_find_exact {A} : forall (rows : list (nat*bool*term*A)) w s t,
  typed_rows_find rows w s t = @ordered_find typed_key typed_compare A (w,s,t) (typed_entries rows).
Proof. intros. unfold typed_rows_find. eapply rows_tree_lookup; eauto using typed_compare_equal, typed_compare_reverse, typed_compare_trans. Qed.
Definition tree_find_variable (rows : list (nat*bool*term*nat)) w s t := typed_rows_find rows w s t.
Definition tree_find_expression (rows : list (nat*bool*term*expr)) w s t := typed_rows_find rows w s t.
Theorem tree_find_variable_exact : forall rows w s t,
  tree_find_variable rows w s t = find_var rows w s t.
Proof. intros. unfold tree_find_variable. rewrite typed_rows_find_exact, typed_list_lookup.
  induction rows as [|[[[width sign] key] value] rows IH]; [reflexivity|].
  simpl. destruct (key_eqb w s t width sign key); [reflexivity|exact IH].
Qed.
Theorem tree_find_expression_exact : forall rows w s t,
  tree_find_expression rows w s t = find_value rows w s t.
Proof. intros. unfold tree_find_expression. rewrite typed_rows_find_exact, typed_list_lookup.
  induction rows as [|[[[width sign] key] value] rows IH]; [reflexivity|].
  simpl. destruct (key_eqb w s t width sign key); [reflexivity|exact IH].
Qed.
Definition division_rows (rows : list typed_key) : list (nat*bool*term*bool) :=
  map (fun '(w,s,t) => (w,s,t,true)) rows.
Definition tree_mem_division rows w s t :=
  match typed_rows_find (division_rows rows) w s t with Some _ => true | None => false end.
Theorem tree_mem_division_exact : forall rows w s t,
  tree_mem_division rows w s t = mem_div rows w s t.
Proof.
  intros rows w s t. unfold tree_mem_division. rewrite typed_rows_find_exact, typed_list_lookup.
  induction rows as [|[[w' s'] t'] rest IH]; [reflexivity|].
  cbn [division_rows map mem_div]. destruct (key_eqb w s t w' s' t'); [reflexivity|exact IH].
Qed.
Definition tree_find_range (rows : list (nat*(Z*Z))) i :=
  @tree_find nat (Z*Z) Nat.compare i (@rows_tree nat (Z*Z) Nat.compare rows).
Theorem tree_find_range_exact : forall rows i, tree_find_range rows i = find_range rows i.
Proof.
  intros rows i. unfold tree_find_range.
  rewrite (@rows_tree_lookup nat (Z*Z) Nat.compare Nat.compare_eq_iff
    natural_compare_reverse natural_compare_transitive rows i).
  induction rows as [|[j r] rest IH]; [reflexivity|].
  cbn [ordered_find find_range]. destruct (Nat.compare i j) eqn:C.
  - apply Nat.compare_eq_iff in C. subst j. now rewrite Nat.eqb_refl.
  - apply Nat.compare_lt_iff in C. assert (B : Nat.eqb i j = false) by (apply Nat.eqb_neq; lia). now rewrite B.
  - apply Nat.compare_gt_iff in C. assert (B : Nat.eqb i j = false) by (apply Nat.eqb_neq; lia). now rewrite B.
Qed.

(* Concrete duplicate rows and different typed domains are deliberately
   tested. No sortedness or uniqueness hypothesis on the logical lists is
   used by the readback theorems. *)
Example tree_variable_first_wins :
  tree_find_variable [(8,false,Var 0,7);(8,false,Var 0,9);(8,true,Var 0,12)] 8 false (Var 0) = Some 7.
Proof. reflexivity. Qed.
Example tree_variable_domain_distinct :
  tree_find_variable [(8,false,Var 0,7);(8,true,Var 0,12)] 8 true (Var 0) = Some 12.
Proof. reflexivity. Qed.
Example tree_division_missing : tree_mem_division [(8,false,Var 0)] 8 true (Var 0) = false.
Proof. reflexivity. Qed.
Example tree_range_first_wins : tree_find_range [(1,(2%Z,3%Z));(1,(4%Z,5%Z))] 1 = Some (2%Z,3%Z).
Proof. reflexivity. Qed.
