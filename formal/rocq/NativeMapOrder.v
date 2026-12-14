(* Ordered view of a Builder expression. The reference translator retains
   registration order, not map iteration order. Sorting here is a change of
   representation, not an operation performed by the native Builder. For
   distinct keys, every row occurs exactly once and the result is in strict
   uint32 key order. No coefficient addition or overflow occurs in this view. *)
From Stdlib Require Import List Bool Arith ZArith Lia Sorting.Sorted Sorting.Permutation.
From CppL Require Import Certificate Linear NativeBuilderArithmetic NativeArithmeticCertificate NativeContainers.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint insert_row (r : nat * Z) (rows : coeffs) : coeffs :=
  match rows with
  | [] => [r]
  | x :: rest => if Nat.leb (fst r) (fst x) then r :: rows
                 else x :: insert_row r rest
  end.
Fixpoint canonical_rows (rows : coeffs) : coeffs :=
  match rows with [] => [] | r :: rest => insert_row r (canonical_rows rest) end.

Lemma insert_row_permutation : forall r rows,
  Permutation (insert_row r rows) (r :: rows).
Proof.
  intros r rows. induction rows as [|x rows IH]; simpl.
  - apply Permutation_refl.
  - destruct (Nat.leb (fst r) (fst x)); [apply Permutation_refl|].
    eapply Permutation_trans; [apply perm_skip; exact IH|apply perm_swap].
Qed.
Theorem canonical_rows_permutation : forall rows,
  Permutation (canonical_rows rows) rows.
Proof.
  induction rows as [|r rows IH]; simpl; [constructor|].
  eapply Permutation_trans; [apply insert_row_permutation|now apply perm_skip].
Qed.
Lemma insert_row_key : forall r rows q,
  In q (map fst (insert_row r rows)) <-> q = fst r \/ In q (map fst rows).
Proof.
  intros r rows q.
  pose proof (Permutation_map (@fst nat Z) (insert_row_permutation r rows)) as P.
  split; intro H.
  - assert (I : In q (fst r :: map fst rows)) by (eapply Permutation_in; [exact P|exact H]). simpl in I. intuition congruence.
  - eapply Permutation_in; [exact (Permutation_sym P)|]. simpl. intuition congruence.
Qed.
Lemma insert_row_sorted : forall r rows,
  StronglySorted Nat.lt (map fst rows) -> ~ In (fst r) (map fst rows) ->
  StronglySorted Nat.lt (map fst (insert_row r rows)).
Proof.
  intros r rows. induction rows as [|x rows IH]; intros S N; simpl in *.
  - repeat constructor.
  - inversion S as [|k ks Tail Above]; subst.
    destruct (Nat.leb (fst r) (fst x)) eqn:B; simpl.
    + apply Nat.leb_le in B.
      assert (L : (fst r < fst x)%nat) by (assert (fst r <> fst x) by (intro E; apply N; left; symmetry; exact E); lia).
      constructor; [exact S|]. constructor; [exact L|].
      eapply Forall_impl; [|exact Above]. intros y H. lia.
    + apply Nat.leb_gt in B. constructor.
      * apply IH; [exact Tail|intuition].
      * apply Forall_forall. intros q I. apply insert_row_key in I as [E|I].
        -- subst q. exact B.
        -- rewrite Forall_forall in Above. now apply Above.
Qed.
Theorem canonical_rows_sorted : forall rows,
  NoDup (map fst rows) -> StronglySorted Nat.lt (map fst (canonical_rows rows)).
Proof.
  induction rows as [|r rows IH]; simpl; intro N; [constructor|].
  inversion N as [|k ks Fresh Tail]; subst.
  apply insert_row_sorted; [now apply IH|]. intro I. apply Fresh.
  eapply Permutation_in; [apply Permutation_map; apply canonical_rows_permutation|exact I].
Qed.
Fixpoint distinct_keys (ks : list nat) : bool :=
  match ks with
  | [] => true
  | k :: rest => negb (existsb (Nat.eqb k) rest) && distinct_keys rest
  end.
Lemma existsb_key : forall k ks, existsb (Nat.eqb k) ks = true <-> In k ks.
Proof.
  intros k ks. rewrite existsb_exists. split.
  - intros [x [I E]]. apply Nat.eqb_eq in E. now subst x.
  - intro I. exists k. split; [exact I|apply Nat.eqb_refl].
Qed.
Theorem distinct_keys_exact : forall ks, distinct_keys ks = true <-> NoDup ks.
Proof.
  induction ks as [|k ks IH]; simpl.
  - split; [intro; constructor|reflexivity].
  - rewrite andb_true_iff, negb_true_iff, IH. split.
    + intros [E N]. constructor; [|exact N]. intro I. apply existsb_key in I. congruence.
    + intro N. inversion N as [|x xs Fresh Tail]; subst. split; [|exact Tail].
      destruct (existsb (Nat.eqb k) ks) eqn:E; [|reflexivity].
      apply existsb_key in E. contradiction.
Qed.
Theorem distinct_rows_have_native_order : forall rows,
  distinct_keys (map fst rows) = true ->
  StronglySorted Nat.lt (map fst (canonical_rows rows)).
Proof. intros rows H. apply canonical_rows_sorted. now apply distinct_keys_exact. Qed.
Lemma linear_permutation : forall sg xs ys,
  Permutation xs ys -> linear sg xs = linear sg ys.
Proof.
  intros sg xs ys P. induction P as [|[v a] xs ys P IH|[v a] [w b] xs|xs ys zs P IH Q J].
  - reflexivity.
  - change (a * sg v + linear sg xs = a * sg v + linear sg ys). now rewrite IH.
  - change (b * sg w + (a * sg v + linear sg xs) = a * sg v + (b * sg w + linear sg xs)). ring.
  - now rewrite IH,J.
Qed.
Theorem canonical_rows_linear : forall rows sg,
  linear sg (canonical_rows rows) = linear sg rows.
Proof. intros. apply linear_permutation. apply canonical_rows_permutation. Qed.
Theorem canonical_expression_equiv : forall e,
  expr_equiv (mkE (canonical_rows (eterms e)) (econst e)) e.
Proof. intros e sg. unfold eval_e. cbn [eterms econst]. now rewrite canonical_rows_linear. Qed.

(* Range checking in the reference model uses exact integers. Its result is
   insensitive to row permutation, including refusal due to a missing range.
   The machine still performs its overflow checks in native map order. *)
Definition range_contribution (s : state) (r : nat * Z) : option (Z * Z) :=
  let (v,c) := r in
  match nth_error (svars s) v with
  | Some x => match arole x with
    | RValue => match var_range s v x with
      | Some (lo,hi) => Some (c * (if 0 <=? c then lo else hi), c * (if 0 <=? c then hi else lo))
      | None => None end
    | RWrap => None end
  | None => None end.
Fixpoint exact_range_fold (s : state) (rows : coeffs) (lo hi : Z) : option (Z * Z) :=
  match rows with
  | [] => Some (lo,hi)
  | r :: rest => match range_contribution s r with
    | Some (l,h) => exact_range_fold s rest (lo+l) (hi+h)
    | None => None end
  end.
Lemma range_terms_fold : forall s rows lo hi,
  range_terms s rows lo hi = exact_range_fold s rows lo hi.
Proof.
  intros s rows. induction rows as [|[v c] rows IH]; intros lo hi; cbn [range_terms exact_range_fold range_contribution]; [reflexivity|].
  destruct (nth_error (svars s) v) as [x|]; [|reflexivity].
  destruct (arole x); [|reflexivity].
  destruct (var_range s v x) as [[l h]|]; [apply IH|reflexivity].
Qed.
Lemma range_fold_permutation : forall s xs ys,
  Permutation xs ys -> forall lo hi, exact_range_fold s xs lo hi = exact_range_fold s ys lo hi.
Proof.
  intros s xs ys P. induction P as [|x xs ys P IH|x y rows|xs ys zs P IH Q J]; intros lo hi; cbn [exact_range_fold].
  - reflexivity.
  - destruct (range_contribution s x) as [[l h]|]; [apply IH|reflexivity].
  - destruct (range_contribution s x) as [[lx hx]|] eqn:X, (range_contribution s y) as [[ly hy]|] eqn:Y; cbn [exact_range_fold]; rewrite ?X, ?Y; try reflexivity.
    replace (lo+ly+lx) with (lo+lx+ly) by lia.
    replace (hi+hy+hx) with (hi+hx+hy) by lia. reflexivity.
  - now rewrite IH,J.
Qed.
Theorem range_terms_permutation : forall s xs ys lo hi,
  Permutation xs ys -> range_terms s xs lo hi = range_terms s ys lo hi.
Proof. intros. rewrite !range_terms_fold. now apply range_fold_permutation. Qed.
Theorem canonical_range_exact : forall s rows lo hi,
  range_terms s (canonical_rows rows) lo hi = range_terms s rows lo hi.
Proof. intros. apply range_terms_permutation. apply canonical_rows_permutation. Qed.

Example reverse_registration_order :
  canonical_rows [(9%nat,2);(3%nat,7);(6%nat,-4)] = [(3%nat,7);(6%nat,-4);(9%nat,2)].
Proof. reflexivity. Qed.
Example distinct_reverse_registration : distinct_keys [9%nat;3%nat;6%nat] = true.
Proof. reflexivity. Qed.
Example duplicate_registration_refused : distinct_keys [9%nat;3%nat;9%nat] = false.
Proof. reflexivity. Qed.

(* Tie the canonical view to the already-existing NativeContainers map
   implementation, rather than assuming it denotes a sorted map. For a
   fresh key, ordered insertion is exactly the map's ordered_put operation. *)
Definition uint_key_rows (rows : coeffs) :=
  @key_ordered nat Nat.compare Z rows.
Lemma natural_compare_reverse : forall a b, Nat.compare a b = Gt -> Nat.compare b a = Lt.
Proof. intros a b H. apply Nat.compare_lt_iff. now apply Nat.compare_gt_iff in H. Qed.
Lemma natural_compare_transitive : forall a b c,
  Nat.compare a b = Lt -> Nat.compare b c = Lt -> Nat.compare a c = Lt.
Proof. intros a b c H I. apply Nat.compare_lt_iff in H,I. apply Nat.compare_lt_iff. lia. Qed.
Lemma insert_row_fresh_map_put : forall r rows,
  ~ In (fst r) (map fst rows) ->
  insert_row r rows = @ordered_put nat Nat.compare Z (fst r) (snd r) rows.
Proof.
  intros [v a] rows. induction rows as [|[w b] rows IH]; intro N; [reflexivity|].
  cbn [insert_row ordered_put fst snd]. destruct (Nat.compare v w) eqn:C.
  - apply Nat.compare_eq_iff in C. subst w. exfalso. apply N. left; reflexivity.
  - apply Nat.compare_lt_iff in C. assert (B : Nat.leb v w = true) by (apply Nat.leb_le; lia).
    now rewrite B.
  - apply Nat.compare_gt_iff in C. assert (B : Nat.leb v w = false) by (apply Nat.leb_gt; lia).
    rewrite B. f_equal. apply IH. intro I. apply N. right; exact I.
Qed.
Fixpoint map_rows_of_list (rows : coeffs) : coeffs :=
  match rows with [] => [] | (v,c) :: rest => @ordered_put nat Nat.compare Z v c (map_rows_of_list rest) end.
Theorem canonical_rows_map_exact : forall rows,
  NoDup (map fst rows) -> canonical_rows rows = map_rows_of_list rows.
Proof.
  induction rows as [|[v a] rows IH]; intro N; [reflexivity|].
  cbn [map fst] in N. inversion N as [|k ks Fresh Tail]; subst.
  cbn [canonical_rows map_rows_of_list].
  rewrite <- (IH Tail). apply insert_row_fresh_map_put. intro I. apply Fresh.
  eapply Permutation_in; [apply Permutation_map; apply canonical_rows_permutation|exact I].
Qed.
Theorem canonical_rows_lookup_exact : forall rows q,
  NoDup (map fst rows) ->
  @ordered_find nat Nat.compare Z q (canonical_rows rows) = @ordered_find nat Nat.compare Z q rows.
Proof.
  induction rows as [|[v a] rows IH]; intros q N; [reflexivity|].
  cbn [map fst] in N. inversion N as [|k ks Fresh Tail]; subst.
  cbn [canonical_rows ordered_find].
  rewrite insert_row_fresh_map_put.
  2: { intro I. apply Fresh. eapply Permutation_in; [apply Permutation_map; apply canonical_rows_permutation|exact I]. }
  cbn [fst snd]. destruct (Nat.compare q v) eqn:C.
  - apply Nat.compare_eq_iff in C. subst q. apply ordered_find_put_same. exact Nat.compare_eq_iff.
  - apply Nat.compare_lt_iff in C. rewrite ordered_find_put_other by (try exact Nat.compare_eq_iff; lia). now apply IH.
  - apply Nat.compare_gt_iff in C. rewrite ordered_find_put_other by (try exact Nat.compare_eq_iff; lia). now apply IH.
Qed.
Theorem canonical_rows_key_order : forall rows,
  distinct_keys (map fst rows) = true -> uint_key_rows (canonical_rows rows).
Proof.
  intros rows D. unfold uint_key_rows, key_ordered, key_lt.
  apply distinct_rows_have_native_order in D. induction D as [|v vs S IH Above].
  - constructor.
  - constructor; [exact IH|]. eapply Forall_impl; [|exact Above]. intros y H.
    now apply Nat.compare_lt_iff.
Qed.

(* The integral-key map now has a concrete comparator instance; its write
   and erase invariants do not require any assumed comparator law. *)
Theorem uint_map_write_wf : forall (m : map_state nat Z) k v,
  @map_wf nat Nat.compare Z m ->
  @map_wf nat Nat.compare Z (@map_write nat Nat.compare Z m k v).
Proof.
  intros m k v H. eapply map_write_wf; eauto using Nat.compare_eq_iff,
    natural_compare_reverse, natural_compare_transitive.
Qed.
Theorem uint_map_remove_wf : forall (m : map_state nat Z) k,
  @map_wf nat Nat.compare Z m ->
  @map_wf nat Nat.compare Z (@map_remove nat Nat.compare Z m k).
Proof. intros. eapply map_remove_wf; eauto. Qed.
