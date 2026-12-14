(* Shared stamped map execution for Reader. No dependency on arithmetic
   coefficients, proof checking, or source capture: the checked combine
   operation is injected by the existing polynomial evaluator. *)
From Stdlib Require Import List Bool Arith ZArith Lia Sorting.Sorted.
From CppL Require Import Syntax Normalize NativeExecution NativeContainers NativeTermOrder NativeTermIdentity.
Import ListNotations.
Local Arguments map_nodes {K V} _.
Local Arguments map_identity {K V} _.
Local Arguments map_next_stamp {K V} _.
Local Open Scope Z_scope.

Lemma factor_term_eqb_refl : forall t, term_eqb t t = true.
Proof. apply term_eqb_reflexive. Qed.
Lemma factor_list_eqb_refl : forall ks, flist_eqb ks ks = true.
Proof. induction ks; cbn [flist_eqb]; [reflexivity|now rewrite factor_term_eqb_refl, IHks]. Qed.
Lemma factor_list_eqb_exact : forall a b, flist_eqb a b = true <-> a=b.
Proof. split; [apply flist_eqb_eq|intros ->; apply factor_list_eqb_refl]. Qed.

Definition factor_compare (a b : list term) : comparison :=
  if flist_eqb a b then Eq else if flt a b then Lt else Gt.
Lemma factor_compare_eq : forall a b, factor_compare a b = Eq <-> a=b.
Proof.
  intros a b. unfold factor_compare. destruct (flist_eqb a b) eqn:E.
  - split; [intro; now apply flist_eqb_eq|intro; reflexivity].
  - destruct (flt a b); split; try discriminate; intro H; subst b;
      rewrite factor_list_eqb_refl in E; discriminate.
Qed.
Lemma factor_compare_lt : forall a b,
  factor_compare a b = Lt <-> a <> b /\ flt a b = true.
Proof.
  intros a b. unfold factor_compare. destruct (flist_eqb a b) eqn:E.
  - apply flist_eqb_eq in E. subst b. split; [discriminate|tauto].
  - assert (N : a <> b) by (intro H; subst; rewrite factor_list_eqb_refl in E; discriminate).
    destruct (flt a b) eqn:F.
    + split; [intro; split; [exact N|reflexivity]|intro; reflexivity].
    + split; [discriminate|intros [_ Bad]; discriminate].
Qed.
Definition factor_map := map_state (list term) Z.
Definition factor_ref := map_reference (list term).
Definition factor_value := @map_value (list term) factor_compare Z.
Definition factor_borrow := @map_borrow (list term) factor_compare Z.
Definition factor_read := @map_read_reference (list term) factor_compare Z.
Definition factor_write := @map_write (list term) factor_compare Z.
Definition factor_remove := @map_remove (list term) factor_compare Z.
Definition factor_emplace := @map_try_emplace (list term) factor_compare Z.
Definition factor_count (m : factor_map) := List.length (map_nodes m).

Lemma factor_write_value : forall m k v, factor_value (factor_write m k v) k = Some v.
Proof. intros. apply map_write_value. exact factor_compare_eq. Qed.
Lemma factor_write_other : forall m k q v, q <> k ->
  factor_value (factor_write m k v) q = factor_value m q.
Proof. intros. apply map_write_other_value; [exact factor_compare_eq|assumption]. Qed.
Lemma factor_remove_value : forall m k, factor_value (factor_remove m k) k = None.
Proof. intros. apply map_remove_value. Qed.
Lemma factor_remove_other : forall m k q, q <> k ->
  factor_value (factor_remove m k) q = factor_value m q.
Proof. intros. apply map_remove_other_value; [exact factor_compare_eq|assumption]. Qed.
Lemma factor_emplace_present : forall m k f n inserted,
  factor_emplace k 0 f m = Returned n inserted ->
  factor_value n k = Some (match factor_value m k with Some c => c | None => 0 end).
Proof.
  intros m k f n inserted E. unfold factor_emplace, map_try_emplace in E.
  destruct (@ordered_find (list term) factor_compare (nat * Z)%type k (map_nodes m)) as [[stamp v]|] eqn:Find.
  - inversion E; subst n. unfold factor_value,map_value. rewrite Find. reflexivity.
  - destruct f; [discriminate|]. inversion E; subst n.
    change (factor_value (factor_write m k 0) k = Some (match factor_value m k with Some c => c | None => 0 end)).
    assert (Empty : factor_value m k = None).
    { unfold factor_value,map_value. now rewrite Find. }
    rewrite Empty. apply factor_write_value.
Qed.
Lemma factor_emplace_other : forall m k q f n inserted,
  q <> k -> factor_emplace k 0 f m = Returned n inserted -> factor_value n q = factor_value m q.
Proof.
  intros m k q f n inserted N E. unfold factor_emplace,map_try_emplace in E.
  destruct (@ordered_find (list term) factor_compare (nat * Z)%type k (map_nodes m)); [inversion E; reflexivity|].
  destruct f; [discriminate|]. inversion E; subst n. apply factor_write_other; exact N.
Qed.
Lemma factor_emplace_raised_unchanged : forall m k f n ex,
  factor_emplace k 0 f m = Raised n ex -> n=m.
Proof. intros. eapply map_try_emplace_exception_unchanged; exact H. Qed.
Lemma factor_borrow_present : forall m k v,
  factor_value m k = Some v -> exists r, factor_borrow m k = Some r /\ factor_read r m = Returned m v.
Proof.
  intros m k v E. unfold factor_value,map_value in E.
  unfold factor_borrow,map_borrow. destruct (@ordered_find (list term) factor_compare (nat * Z)%type k (map_nodes m)) as [[stamp x]|] eqn:F; [|discriminate].
  inversion E; subst x. eexists. split; [reflexivity|].
  unfold factor_read,map_read_reference. simpl. now rewrite Nat.eqb_refl,F,Nat.eqb_refl.
Qed.
Theorem factor_write_borrow_same : forall m k r v,
  factor_borrow m k = Some r -> factor_borrow (factor_write m k v) k = Some r.
Proof.
  intros m k r v B. unfold factor_borrow,map_borrow in *.
  unfold factor_write,map_write. destruct (@ordered_find (list term) factor_compare (nat * Z)%type k (map_nodes m)) as [[stamp old]|] eqn:F; [|discriminate].
  cbn [map_nodes map_identity]. rewrite ordered_find_put_same by exact factor_compare_eq. exact B.
Qed.
Theorem factor_write_ref_read : forall m k r v,
  factor_borrow m k = Some r -> factor_read r (factor_write m k v) = Returned (factor_write m k v) v.
Proof. intros. apply map_write_keeps_own_reference; [exact factor_compare_eq|exact H]. Qed.
Theorem factor_erase_updated_ref_dead : forall m k r,
  factor_borrow m k = Some r -> factor_read r (factor_remove (factor_write m k 0) k) = Undefined.
Proof.
  intros. apply map_erase_invalidates_reference. now apply factor_write_borrow_same.
Qed.

Inductive accumulate_status := AccumulateOK | AccumulateOverflow | AccumulateTermLimit.
Definition accumulate_limit max_terms (m : factor_map) :=
  if Nat.leb (factor_count m) max_terms then AccumulateOK else AccumulateTermLimit.
Definition accumulate_commit max_terms (m : factor_map) k c :=
  let assigned := factor_write m k c in
  let after := if c =? 0 then factor_remove assigned k else assigned in
  Returned after (accumulate_limit max_terms after).
Definition factor_mutate (combine : Z -> Z -> option Z) max_terms k c failure : computation factor_map accumulate_status := fun m =>
  match factor_emplace k 0 failure m with
  | Returned n _ => match factor_borrow n k with
      | None => Undefined
      | Some r => match factor_read r n with
          | Returned _ old => match combine old c with
              | Some next => accumulate_commit max_terms n k next
              | None => Returned n AccumulateOverflow end
          | Raised t ex => Raised t ex | Undefined => Undefined | Terminated => Terminated end end
  | Raised t ex => Raised t ex | Undefined => Undefined | Terminated => Terminated end.

Theorem factor_mutate_defined : forall combine max_terms k c failure m,
  factor_mutate combine max_terms k c failure m <> Undefined.
Proof.
  intros combine max_terms k c failure m. unfold factor_mutate.
  destruct (factor_emplace k 0 failure m) as [n inserted|n ex| |] eqn:E; try discriminate.
  - pose proof (factor_emplace_present m k failure n inserted E) as P.
    destruct (factor_borrow_present _ _ _ P) as [r [B Read]]. rewrite B,Read.
    destruct (combine (match factor_value m k with Some old => old | None => 0 end) c);
      unfold accumulate_commit; discriminate.
  - unfold factor_emplace,map_try_emplace in E. destruct (@ordered_find (list term) factor_compare (nat * Z)%type k (map_nodes m)); [discriminate|].
    destruct failure; discriminate.
Qed.
Theorem factor_mutate_exception_atomic : forall combine max_terms k c failure m n ex,
  factor_mutate combine max_terms k c failure m = Raised n ex -> n=m.
Proof.
  intros combine max_terms k c failure m n ex E. unfold factor_mutate in E.
  destruct (factor_emplace k 0 failure m) as [t inserted|t err| |] eqn:F; try discriminate.
  - pose proof (factor_emplace_present m k failure t inserted F) as P.
    destruct (factor_borrow_present _ _ _ P) as [r [B Read]]. rewrite B,Read in E.
    destruct (combine (match factor_value m k with Some old => old | None => 0 end) c);
      unfold accumulate_commit in E; discriminate.
  - inversion E; subst. eapply factor_emplace_raised_unchanged; eauto.
Qed.

(* Erase only the allocation stamps at the boundary to the existing
   mathematical polynomial representation. Importing rows creates fresh
   stamps; it does not sort, merge, or otherwise repair the input. *)
Definition factor_rows := list mono.
Definition factor_nodes := list (list term * (nat * Z))%type.
Definition strip_factor (n : list term * (nat * Z)) : mono := (fst n, snd (snd n)).
Definition factor_view (m : factor_map) : factor_rows := map strip_factor (map_nodes m).
Fixpoint stamp_factor_rows (first : nat) (xs : factor_rows) : factor_nodes :=
  match xs with [] => [] | (k,v)::rest => (k,(first,v))::stamp_factor_rows (S first) rest end.
Definition factor_import (identity : nat) (xs : factor_rows) : factor_map :=
  {| map_identity := identity; map_next_stamp := length xs; map_nodes := stamp_factor_rows 0%nat xs |}.
Lemma strip_stamped_rows : forall xs first,
  map strip_factor (stamp_factor_rows first xs) = xs.
Proof. induction xs as [|[k v] xs IH]; intros first; simpl; [reflexivity|now rewrite IH]. Qed.
Theorem factor_import_exact : forall id xs, factor_view (factor_import id xs) = xs.
Proof. intros. apply strip_stamped_rows. Qed.
Lemma stamp_rows_below : forall xs first,
  Forall (fun n => (fst (snd n) < first + length xs)%nat) (stamp_factor_rows first xs).
Proof.
  induction xs as [|[k v] xs IH]; intros first; simpl; [constructor|].
  constructor; [cbn; lia|]. eapply Forall_impl; [|apply IH]. intros [q [stamp z]] H. simpl in *. lia.
Qed.
Lemma factor_import_stamps : forall id xs,
  Forall (fun n => (fst (snd n) < map_next_stamp (factor_import id xs))%nat)
    (map_nodes (factor_import id xs)).
Proof. intros. change (Forall (fun n => (fst (snd n) < 0 + length xs)%nat) (stamp_factor_rows 0%nat xs)). apply stamp_rows_below. Qed.
Definition find_factor_row := @ordered_find (list term) factor_compare Z.
Definition put_factor_row := @ordered_put (list term) factor_compare Z.
Definition erase_factor_row := @ordered_erase (list term) factor_compare Z.
Definition find_factor_node := @ordered_find (list term) factor_compare (nat*Z)%type.
Definition put_factor_node := @ordered_put (list term) factor_compare (nat*Z)%type.
Definition erase_factor_node := @ordered_erase (list term) factor_compare (nat*Z)%type.
Lemma strip_find : forall ns k,
  option_map snd (find_factor_node k ns) = find_factor_row k (map strip_factor ns).
Proof.
  induction ns as [|[q [stamp v]] ns IH]; intros k; [reflexivity|].
  cbn [find_factor_node find_factor_row map strip_factor ordered_find fst snd].
  destruct (factor_compare k q); [reflexivity|apply IH|apply IH].
Qed.
Lemma strip_put : forall ns k stamp v,
  map strip_factor (put_factor_node k (stamp,v) ns) = put_factor_row k v (map strip_factor ns).
Proof.
  induction ns as [|[q [old x]] ns IH]; intros k stamp v; [reflexivity|].
  cbn [put_factor_node put_factor_row map strip_factor ordered_put fst snd].
  destruct (factor_compare k q); cbn [map strip_factor fst snd]; try reflexivity.
  f_equal. apply IH.
Qed.
Lemma strip_erase : forall ns k,
  map strip_factor (erase_factor_node k ns) = erase_factor_row k (map strip_factor ns).
Proof.
  induction ns as [|[q [stamp v]] ns IH]; intros k; [reflexivity|].
  cbn [erase_factor_node erase_factor_row map strip_factor ordered_erase fst snd].
  destruct (factor_compare k q); cbn [map strip_factor fst snd]; now rewrite IH.
Qed.
Theorem factor_value_view : forall m k, factor_value m k = find_factor_row k (factor_view m).
Proof. intros. unfold factor_value,map_value,factor_view. apply strip_find. Qed.
Theorem factor_write_view : forall m k v,
  factor_view (factor_write m k v) = put_factor_row k v (factor_view m).
Proof.
  intros. unfold factor_write,map_write,factor_view.
  destruct (@ordered_find (list term) factor_compare (nat*Z)%type k (map_nodes m)) as [[stamp old]|]; cbn [map_nodes]; apply strip_put.
Qed.
Theorem factor_remove_view : forall m k,
  factor_view (factor_remove m k) = erase_factor_row k (factor_view m).
Proof. intros. unfold factor_remove,map_remove,factor_view. cbn [map_nodes]. apply strip_erase. Qed.
Lemma factor_count_view : forall m, factor_count m = length (factor_view m).
Proof. intros. unfold factor_count,factor_view. now rewrite map_length. Qed.
Lemma factor_compare_self : forall k, factor_compare k k = Eq.
Proof. intros. apply factor_compare_eq. reflexivity. Qed.
Lemma put_factor_twice : forall xs k a b,
  put_factor_row k b (put_factor_row k a xs) = put_factor_row k b xs.
Proof.
  induction xs as [|[q x] xs IH]; intros k a b;
    unfold put_factor_row; cbn [ordered_put].
  - now rewrite factor_compare_self.
  - destruct (factor_compare k q) eqn:C; cbn [ordered_put].
    + now rewrite factor_compare_self.
    + now rewrite factor_compare_self.
    + rewrite C. f_equal. apply IH.
Qed.
Lemma erase_factor_put : forall xs k v,
  erase_factor_row k (put_factor_row k v xs) = erase_factor_row k xs.
Proof.
  induction xs as [|[q x] xs IH]; intros k v; unfold erase_factor_row, put_factor_row; cbn [ordered_erase ordered_put].
  - now rewrite factor_compare_self.
  - destruct (factor_compare k q) eqn:C; cbn [ordered_erase].
    + now rewrite factor_compare_self.
    + rewrite factor_compare_self. cbn [ordered_erase]. now rewrite C.
    + rewrite C. f_equal. apply IH.
Qed.
Lemma erase_absent_factor : forall xs k,
  find_factor_row k xs = None -> erase_factor_row k xs = xs.
Proof.
  induction xs as [|[q x] xs IH]; intros k E; [reflexivity|].
  cbn [find_factor_row erase_factor_row ordered_find ordered_erase] in *.
  destruct (factor_compare k q); [discriminate| |]; f_equal; now apply IH.
Qed.
Definition factor_finish k (next : Z) (xs : factor_rows) :=
  if next =? 0 then erase_factor_row k xs else put_factor_row k next xs.
Lemma factor_finish_after_emplace : forall xs k next,
  factor_finish k next (put_factor_row k 0 xs) = factor_finish k next xs.
Proof. intros. unfold factor_finish. destruct (next =? 0); [apply erase_factor_put|apply put_factor_twice]. Qed.
Lemma factor_emplace_view : forall m k f n inserted,
  factor_emplace k 0 f m = Returned n inserted ->
  factor_view n = factor_view m \/ factor_view n = put_factor_row k 0 (factor_view m).
Proof.
  intros m k f n inserted E. unfold factor_emplace,map_try_emplace in E.
  destruct (@ordered_find (list term) factor_compare (nat*Z)%type k (map_nodes m)); [inversion E; left; reflexivity|].
  destruct f; [discriminate|]. inversion E; subst n. right. apply factor_write_view.
Qed.
Lemma factor_commit_view : forall max_terms m k v n status,
  accumulate_commit max_terms m k v = Returned n status ->
  factor_view n = factor_finish k v (factor_view m).
Proof.
  intros max_terms m k v n status E. unfold accumulate_commit in E. unfold factor_finish.
  destruct (v =? 0); inversion E; subst n;
    rewrite ?factor_remove_view, factor_write_view;
    [apply erase_factor_put|reflexivity].
Qed.
Theorem factor_mutate_projects : forall combine max_terms k c failure m n,
  factor_mutate combine max_terms k c failure m = Returned n AccumulateOK ->
  exists next, combine (match find_factor_row k (factor_view m) with Some old => old | None => 0 end) c = Some next /\
  factor_view n = factor_finish k next (factor_view m) /\
  (length (factor_view n) <= max_terms)%nat.
Proof.
  intros combine max_terms k c failure m n E. unfold factor_mutate in E.
  destruct (factor_emplace k 0 failure m) as [t inserted|t ex| |] eqn:F; try discriminate.
  pose proof (factor_emplace_present m k failure t inserted F) as P.
  destruct (factor_borrow_present _ _ _ P) as [r [B Read]]. rewrite B,Read in E.
  destruct (combine (match factor_value m k with Some old => old | None => 0 end) c) as [v|] eqn:V; [|discriminate].
  exists v. split.
  - rewrite <- factor_value_view. exact V.
  - split.
    + rewrite (factor_commit_view _ _ _ _ _ _ E).
      destruct (factor_emplace_view _ _ _ _ _ F) as [T|T]; rewrite T;
        [reflexivity|apply factor_finish_after_emplace].
    + unfold accumulate_commit in E.
      cbn zeta in E.
      remember (factor_write t k v) as assigned.
      remember (if v =? 0 then factor_remove assigned k else assigned) as final.
      assert (State : final = n) by congruence.
      assert (Status : accumulate_limit max_terms final = AccumulateOK) by congruence.
      unfold accumulate_limit in Status.
      destruct (Nat.leb (factor_count final) max_terms) eqn:Bound; [|discriminate].
      rewrite <- State, <- factor_count_view. now apply Nat.leb_le in Bound.
Qed.

(* The list reference stops at the first key not smaller than the queried
   key; the map searches every key for equality. Require the exact local
   consistency property needed by both operations, before using a result.
   In particular neither an out-of-order duplicate nor a duplicate behind
   an equal key can be hidden by the early stopping point. *)
Definition factor_tail_after (k : list term) (xs : factor_rows) : bool :=
  forallb (fun row => match factor_compare k (fst row) with Lt => true | _ => false end) xs.
Lemma factor_tail_after_exact : forall k xs, factor_tail_after k xs = true ->
  Forall (fun q => factor_compare k q = Lt) (map fst xs).
Proof.
  intros k xs E. apply Forall_forall. intros q H. apply in_map_iff in H as [row [<- I]].
  unfold factor_tail_after in E. rewrite forallb_forall in E. specialize (E row I).
  destruct (factor_compare k (fst row)); [discriminate|reflexivity|discriminate].
Qed.
Lemma factor_tail_absent : forall k xs, factor_tail_after k xs = true -> find_factor_row k xs = None.
Proof.
  intros k xs. induction xs as [|[q v] xs IH]; intro E; [reflexivity|].
  unfold factor_tail_after in E. cbn [forallb fst] in E. apply andb_true_iff in E as [K R].
  cbn [find_factor_row ordered_find]. destruct (factor_compare k q); [discriminate|now apply IH|discriminate].
Qed.
Fixpoint factor_search_guard (k : list term) (xs : factor_rows) : bool :=
  match xs with [] => true | (q,_)::rest =>
    match factor_compare k q with
    | Eq | Lt => factor_tail_after k rest
    | Gt => factor_search_guard k rest
    end end.
Lemma factor_compare_eq_false : forall k q,
  factor_compare k q <> Eq -> flist_eqb k q = false.
Proof. intros k q N. unfold factor_compare in N. destruct (flist_eqb k q); [contradiction|reflexivity]. Qed.
Lemma factor_compare_gt_bits : forall k q,
  factor_compare k q = Gt -> flist_eqb k q = false /\ flt k q = false.
Proof.
  intros k q E. unfold factor_compare in E. destruct (flist_eqb k q); [discriminate|].
  destruct (flt k q); [discriminate|auto].
Qed.
Theorem factor_finish_matches_ins : forall modulus k c xs,
  factor_search_guard k xs = true -> c mod modulus = c -> c <> 0 ->
  factor_finish k (((match find_factor_row k xs with Some old => old | None => 0 end)+c) mod modulus) xs =
  ins modulus k c xs.
Proof.
  intros modulus k c xs. induction xs as [|[q x] xs IH]; intros G C N.
  - cbn [find_factor_row ordered_find ins]. unfold factor_finish.
    rewrite Z.add_0_l, C. assert (B : (c =? 0) = false) by (apply Z.eqb_neq; exact N).
    now rewrite B.
  - cbn [factor_search_guard find_factor_row ordered_find ins] in *.
    destruct (factor_compare k q) eqn:K.
    + apply factor_compare_eq in K as Same. subst q.
      rewrite factor_list_eqb_refl. unfold factor_finish.
      destruct ((x+c) mod modulus =? 0) eqn:Zero;
        cbn [erase_factor_row put_factor_row ordered_erase ordered_put]; rewrite factor_compare_self.
      * apply erase_absent_factor. now apply factor_tail_absent.
      * reflexivity.
    + pose proof (proj1 (factor_compare_lt k q) K) as [Different Less].
      assert (B : flist_eqb k q = false) by (destruct (flist_eqb k q) eqn:E; [apply flist_eqb_eq in E; contradiction|reflexivity]).
      rewrite B,Less. pose proof (factor_tail_absent k xs G) as F. rewrite F.
      rewrite Z.add_0_l,C. unfold factor_finish.
      assert (ZC : (c =? 0) = false) by (apply Z.eqb_neq; exact N).
      rewrite ZC. cbn [put_factor_row ordered_put]. now rewrite K.
    + destruct (factor_compare_gt_bits k q K) as [B L]. rewrite B,L.
      specialize (IH G C N). unfold factor_finish in *.
      destruct ((match find_factor_row k xs with Some old => old | None => 0 end + c) mod modulus =? 0) eqn:Zero;
        cbn [erase_factor_row put_factor_row ordered_erase ordered_put]; rewrite K; f_equal; exact IH.
Qed.

(* Degree then lexicographic factor order, as in FactorOrder::operator().
   This is the represented-value comparison, not a proof of the C++ type
   spelling or comparator implementation. Check the concrete comparisons
   used by a mutation against structural equality, including reversed order. *)
Definition native_factor_order (a b : list term) :=
  match Nat.compare (length a) (length b) with Eq => lcmp a b | r => r end.
Lemma native_factor_order_lt : forall a b,
  native_factor_order a b = Lt <-> flt a b = true.
Proof.
  intros a b. unfold native_factor_order, flt.
  destruct (Nat.compare (length a) (length b)) eqn:C.
  - apply Nat.compare_eq_iff in C. rewrite C, Nat.ltb_irrefl, Nat.eqb_refl. simpl.
    destruct (lcmp a b); simpl; split; congruence.
  - apply Nat.compare_lt_iff in C. apply Nat.ltb_lt in C. rewrite C. simpl. split; reflexivity.
  - apply Nat.compare_gt_iff in C.
    assert (L : Nat.ltb (length a) (length b) = false) by (apply Nat.ltb_ge; lia).
    assert (E : Nat.eqb (length a) (length b) = false) by (apply Nat.eqb_neq; lia).
    rewrite L,E. simpl. split; discriminate.
Qed.
Definition same_comparison (a b : comparison) :=
  match a,b with Eq,Eq | Lt,Lt | Gt,Gt => true | _,_ => false end.
Lemma same_comparison_exact : forall a b, same_comparison a b = true <-> a=b.
Proof. destruct a,b; simpl; split; congruence. Qed.
Definition reverse_comparison (r : comparison) := match r with Eq => Eq | Lt => Gt | Gt => Lt end.
(* The represented native comparator is now a proved strict weak order.
   Only equality compatibility with structural factors needs a dynamic test.
   Previously every guard repeated both comparisons in both directions. *)
Lemma native_factor_degree_order : forall a b, native_factor_order a b = degree_order a b.
Proof. intros. unfold native_factor_order,degree_order,lex. destruct (Nat.compare (length a) (length b)); reflexivity. Qed.
Theorem native_factor_order_self : forall a, native_factor_order a a = Eq.
Proof. intros. rewrite native_factor_degree_order. apply degree_order_self. Qed.
Theorem native_factor_order_reverse : forall a b,
  native_factor_order a b = reverse_comparison (native_factor_order b a).
Proof.
  intros. rewrite !native_factor_degree_order. rewrite degree_order_reverse at 1.
  destruct (degree_order b a); reflexivity.
Qed.
Theorem native_factor_order_trans : forall a b c,
  native_factor_order a b = Lt -> native_factor_order b c = Lt -> native_factor_order a c = Lt.
Proof. intros a b c. rewrite !native_factor_degree_order. apply degree_order_trans. Qed.
Theorem native_factor_order_strict_weak :
  (forall a, native_factor_order a a <> Lt) /\
  (forall a b c, native_factor_order a b = Lt -> native_factor_order b c = Lt -> native_factor_order a c = Lt) /\
  (forall a b c, native_factor_order a b <> Lt -> native_factor_order b a <> Lt ->
     native_factor_order b c <> Lt -> native_factor_order c b <> Lt ->
     native_factor_order a c <> Lt /\ native_factor_order c a <> Lt).
Proof.
  destruct degree_order_strict_weak as [R [T E]].
  split; [intros a; rewrite native_factor_degree_order; apply R|]. split.
  - apply native_factor_order_trans.
  - intros a b c. rewrite !native_factor_degree_order. apply E.
Qed.
Lemma native_factor_non_eq_distinct : forall a b, native_factor_order a b <> Eq -> a <> b.
Proof. intros a b N ->. apply N, native_factor_order_self. Qed.
Lemma native_factor_non_eq_agrees : forall a b, native_factor_order a b <> Eq ->
  native_factor_order a b = factor_compare a b.
Proof.
  intros a b N. assert (D : a <> b) by (apply native_factor_non_eq_distinct; exact N).
  assert (E : flist_eqb a b = false).
  { destruct (flist_eqb a b) eqn:E; [apply flist_eqb_eq in E; contradiction|reflexivity]. }
  unfold factor_compare. rewrite E. destruct (native_factor_order a b) eqn:C; [contradiction| |].
  - apply native_factor_order_lt in C. rewrite C. reflexivity.
  - destruct (flt a b) eqn:F; [apply native_factor_order_lt in F; congruence|reflexivity].
Qed.
Theorem factor_compare_lt_exact_native : forall a b,
  factor_compare a b = Lt <-> native_factor_order a b = Lt.
Proof.
  intros a b. split.
  - intro E. apply factor_compare_lt in E as [_ L]. now apply native_factor_order_lt.
  - intro E. rewrite <- native_factor_non_eq_agrees by congruence. exact E.
Qed.
Theorem factor_compare_lt_trans : forall a b c,
  factor_compare a b = Lt -> factor_compare b c = Lt -> factor_compare a c = Lt.
Proof.
  intros a b c A B. apply factor_compare_lt_exact_native in A,B.
  apply factor_compare_lt_exact_native. eapply native_factor_order_trans; eauto.
Qed.
Theorem native_factor_equal_exact : forall a b, native_factor_order a b = Eq <-> a=b.
Proof. intros a b. rewrite native_factor_degree_order. apply degree_compare_equal_exact. Qed.
Theorem factor_compare_native_exact : forall a b, native_factor_order a b = factor_compare a b.
Proof.
  intros a b. destruct (native_factor_order a b) eqn:E.
  - apply native_factor_equal_exact in E. subst b. now rewrite factor_compare_self.
  - rewrite <- E. apply native_factor_non_eq_agrees. congruence.
  - rewrite <- E. apply native_factor_non_eq_agrees. congruence.
Qed.
Theorem factor_compare_reverse_exact : forall a b, factor_compare a b = CompOpp (factor_compare b a).
Proof. intros a b. rewrite <- !factor_compare_native_exact. apply native_factor_order_reverse. Qed.
Theorem factor_compare_gt_reverse : forall a b, factor_compare a b = Gt -> factor_compare b a = Lt.
Proof. intros a b E. rewrite factor_compare_reverse_exact, E. reflexivity. Qed.
Definition factor_order_agrees k q :=
  match native_factor_order k q with Eq => flist_eqb k q | _ => true end.
Theorem factor_order_agrees_exact : forall k q,
  factor_order_agrees k q = true <->
    native_factor_order k q = factor_compare k q /\ native_factor_order q k = factor_compare q k /\
    factor_compare k q = reverse_comparison (factor_compare q k).
Proof.
  intros k q. split.
  - unfold factor_order_agrees. destruct (native_factor_order k q) eqn:C; intro E.
    + apply flist_eqb_eq in E. subst q. rewrite native_factor_order_self, factor_compare_self.
      repeat split; reflexivity.
    + assert (R : native_factor_order q k = Gt).
      { rewrite native_factor_order_reverse, C. reflexivity. }
      pose proof (native_factor_non_eq_agrees k q ltac:(congruence)) as A.
      pose proof (native_factor_non_eq_agrees q k ltac:(congruence)) as B.
      split; [congruence|]. split; [exact B|]. rewrite <- A, <- B, C, R. reflexivity.
    + assert (R : native_factor_order q k = Lt).
      { rewrite native_factor_order_reverse, C. reflexivity. }
      pose proof (native_factor_non_eq_agrees k q ltac:(congruence)) as A.
      pose proof (native_factor_non_eq_agrees q k ltac:(congruence)) as B.
      split; [congruence|]. split; [exact B|]. rewrite <- A, <- B, C, R. reflexivity.
  - intros [A _]. unfold factor_order_agrees. destruct (native_factor_order k q) eqn:C; try reflexivity.
    assert (E : factor_compare k q = Eq) by congruence. apply factor_compare_eq in E. subst q.
    apply factor_list_eqb_refl.
Qed.
Definition factor_order_guard k (xs : factor_rows) :=
  factor_order_agrees k k && forallb (fun row => factor_order_agrees k (fst row)) xs.
Theorem factor_order_guard_exact : forall k xs,
  factor_order_guard k xs = true -> forall q, q=k \/ In q (map fst xs) ->
  native_factor_order k q = factor_compare k q /\ native_factor_order q k = factor_compare q k /\
  factor_compare k q = reverse_comparison (factor_compare q k).
Proof.
  intros k xs E q I. unfold factor_order_guard in E. apply andb_true_iff in E as [Self Rest].
  apply factor_order_agrees_exact.
  destruct I as [->|I]; [exact Self|]. apply in_map_iff in I as [row [<- InRow]].
  rewrite forallb_forall in Rest. now apply Rest.
Qed.

Theorem factor_order_agrees_always : forall k q, factor_order_agrees k q = true.
Proof.
  intros k q. unfold factor_order_agrees. destruct (native_factor_order k q) eqn:E; try reflexivity.
  apply native_factor_equal_exact in E. subst q. apply factor_list_eqb_refl.
Qed.
Theorem factor_order_guard_always : forall k xs, factor_order_guard k xs = true.
Proof.
  intros k xs. unfold factor_order_guard. rewrite factor_order_agrees_always. cbn [andb].
  apply forallb_forall. intros; apply factor_order_agrees_always.
Qed.

Definition factor_sorted (xs : factor_rows) : Prop :=
  @key_ordered (list term) factor_compare Z xs.
Lemma factor_sorted_empty : factor_sorted [].
Proof. unfold factor_sorted,key_ordered. constructor. Qed.
Lemma factor_sorted_single : forall k c, factor_sorted [(k,c)].
Proof. intros. unfold factor_sorted,key_ordered. repeat constructor. Qed.
Lemma factor_tail_after_complete : forall k xs,
  Forall (fun q => factor_compare k q = Lt) (map fst xs) -> factor_tail_after k xs = true.
Proof.
  intros k xs F. unfold factor_tail_after. apply forallb_forall. intros row I.
  rewrite Forall_forall in F. rewrite (F (fst row)) by (apply in_map; exact I). reflexivity.
Qed.
Theorem factor_sorted_search_guard : forall xs k,
  factor_sorted xs -> factor_search_guard k xs = true.
Proof.
  induction xs as [|[q v] xs IH]; intros k S; [reflexivity|].
  unfold factor_sorted,key_ordered in S. cbn [map fst] in S.
  inversion S as [|head keys Tail Above]; subst.
  cbn [factor_search_guard]. destruct (factor_compare k q) eqn:C.
  - apply factor_compare_eq in C. subst k. apply factor_tail_after_complete. exact Above.
  - apply factor_tail_after_complete. eapply Forall_impl; [|exact Above].
    intros r R. unfold key_lt in R. eapply factor_compare_lt_trans; eauto.
  - apply IH. exact Tail.
Qed.
Lemma factor_order_guard_tail : forall k q v xs,
  factor_order_guard k ((q,v)::xs) = true -> factor_order_guard k xs = true.
Proof.
  intros k q v xs E. unfold factor_order_guard in *. cbn [forallb fst] in E.
  apply andb_true_iff in E as [Self Rest]. apply andb_true_iff in Rest as [_ Rest].
  now rewrite Self, Rest.
Qed.
Theorem factor_put_preserves_sorted : forall k v xs,
  factor_sorted xs -> factor_search_guard k xs = true -> factor_order_guard k xs = true ->
  factor_sorted (put_factor_row k v xs).
Proof.
  intros k v xs. induction xs as [|[q x] xs IH]; intros Sorted Search Order.
  - unfold factor_sorted,key_ordered,put_factor_row. cbn [ordered_put map fst]. repeat constructor.
  - pose proof (factor_order_guard_tail k q x xs Order) as TailOrder.
    pose proof (factor_order_guard_exact k ((q,x)::xs) Order q ltac:(right; left; reflexivity)) as [_ [_ Rev]].
    unfold factor_sorted,key_ordered in *. cbn [map fst] in Sorted.
    inversion Sorted as [|head keys Tail Above]; subst.
    cbn [factor_search_guard] in Search. cbn [put_factor_row ordered_put].
    destruct (factor_compare k q) eqn:C; cbn [map fst].
    + apply factor_compare_eq in C. subst q. constructor; assumption.
    + constructor; [exact Sorted|]. constructor; [exact C|].
      apply factor_tail_after_exact in Search. exact Search.
    + constructor.
      * apply IH; assumption.
      * apply ordered_put_forall; [exact Above|]. unfold key_lt in *.
        try rewrite C in Rev. destruct (factor_compare q k); discriminate || reflexivity.
Qed.
Theorem factor_finish_preserves_sorted : forall k v xs,
  factor_sorted xs -> factor_search_guard k xs = true -> factor_order_guard k xs = true ->
  factor_sorted (factor_finish k v xs).
Proof.
  intros k v xs S G O. unfold factor_finish. destruct (v =? 0).
  - unfold factor_sorted,erase_factor_row. now apply ordered_erase_sorted.
  - now apply factor_put_preserves_sorted.
Qed.
Lemma factor_sorted_keys_unique : forall xs, factor_sorted xs -> NoDup (map fst xs).
Proof.
  intros xs S. unfold factor_sorted,key_ordered in S.
  induction S as [|k ks Tail IH Above]; [constructor|]. constructor; [|exact IH].
  intro I. rewrite Forall_forall in Above. specialize (Above k I). unfold key_lt in Above.
  rewrite factor_compare_self in Above. discriminate.
Qed.

(* Only a successful checked map mutation projects to an arithmetic result.
   There is no call to the older insertion routine at runtime. *)
Definition factor_execute_rows (combine : Z -> Z -> option Z) max_terms k c (xs : factor_rows) : option factor_rows :=
  if factor_search_guard k xs then
    match factor_mutate combine max_terms k c None (factor_import 0%nat xs) with
    | Returned n AccumulateOK => Some (factor_view n)
    | _ => None end
  else None.
Theorem factor_execute_rows_projects : forall combine max_terms k c xs ys,
  factor_execute_rows combine max_terms k c xs = Some ys ->
  factor_search_guard k xs = true /\ factor_order_guard k xs = true /\
  exists next, combine (match find_factor_row k xs with Some old => old | None => 0 end) c = Some next /\
    ys = factor_finish k next xs /\ (length ys <= max_terms)%nat.
Proof.
  intros combine max_terms k c xs ys E. unfold factor_execute_rows in E.
  destruct (factor_search_guard k xs) eqn:G; [|discriminate].
  split; [reflexivity|]. split; [apply factor_order_guard_always|].
  destruct (factor_mutate combine max_terms k c None (factor_import 0%nat xs)) as [n status|n ex| |] eqn:M; try discriminate.
  destruct status; try discriminate. inversion E; subst ys.
  destruct (factor_mutate_projects _ _ _ _ _ _ _ M) as [next [V [R Bound]]].
  rewrite factor_import_exact in V,R. exists next. repeat split; assumption.
Qed.

Theorem factor_execute_rows_sorted : forall combine max_terms k c xs ys,
  factor_sorted xs -> factor_execute_rows combine max_terms k c xs = Some ys ->
  factor_sorted ys /\ NoDup (map fst ys).
Proof.
  intros combine max_terms k c xs ys S E.
  destruct (factor_execute_rows_projects _ _ _ _ _ _ E) as [G [O [v [_ [-> _]]]]].
  assert (W : factor_sorted (factor_finish k v xs)) by (now apply factor_finish_preserves_sorted).
  split; [exact W|now apply factor_sorted_keys_unique].
Qed.

Example map_search_duplicate_hidden : factor_search_guard [Var 1%nat] [([Var 2%nat],3);([Var 1%nat],4)] = false.
Proof. reflexivity. Qed.
Example map_search_duplicate_equal : factor_search_guard [Var 1%nat] [([Var 1%nat],3);([Var 1%nat],4)] = false.
Proof. reflexivity. Qed.
Example map_rows_cancel : factor_execute_rows (fun a b => Some (a+b)) 2 [Var 0%nat] (-3)
  [([Var 0%nat],3);([Var 1%nat],4)] = Some [([Var 1%nat],4)].
Proof. vm_compute. reflexivity. Qed.
Example map_rows_insert_degree_order : factor_execute_rows (fun a b => Some (a+b)) 2 [Var 9%nat] 3
  [([Var 0%nat;Var 0%nat],4)] = Some [([Var 9%nat],3);([Var 0%nat;Var 0%nat],4)].
Proof. vm_compute. reflexivity. Qed.
Example map_rows_no_positive_fallback : factor_execute_rows (fun a b => Some (a+b)) 3 [Var 1%nat] 2
  [([Var 2%nat],3);([Var 1%nat],4)] = None.
Proof. vm_compute. reflexivity. Qed.

(* Instantiate the existing ordered-container theorems with the now fully
   specified factor comparator. All comparator laws are proved above. *)
Theorem factor_native_map_write_wf : forall m k v,
  @map_wf (list term) factor_compare Z m ->
  @map_wf (list term) factor_compare Z (factor_write m k v).
Proof.
  intros. eapply map_write_wf; eauto using factor_compare_eq,
    factor_compare_gt_reverse, factor_compare_lt_trans.
Qed.
Theorem factor_native_map_erase_wf : forall m k,
  @map_wf (list term) factor_compare Z m ->
  @map_wf (list term) factor_compare Z (factor_remove m k).
Proof. intros. eapply map_remove_wf; eauto. Qed.
Theorem factor_import_native_wf : forall id xs,
  factor_sorted xs -> @map_wf (list term) factor_compare Z (factor_import id xs).
Proof.
  intros id xs S. split; [|apply factor_import_stamps].
  unfold factor_sorted,key_ordered in *. unfold factor_import; cbn [map_nodes].
  assert (E : forall rows first, map fst (stamp_factor_rows first rows) = map fst rows).
  { induction rows as [|[k v] rows IH]; intros first; simpl; [reflexivity|now rewrite IH]. }
  now rewrite E.
Qed.
Theorem factor_execute_rows_sorted_no_order_refusal : forall combine cap k c xs,
  factor_sorted xs -> factor_execute_rows combine cap k c xs =
    match factor_mutate combine cap k c None (factor_import 0%nat xs) with
    | Returned n AccumulateOK => Some (factor_view n) | _ => None end.
Proof. intros. unfold factor_execute_rows. now rewrite factor_sorted_search_guard. Qed.
