(* The maps of the kernel, searched as their trees are (NativeCxxSearch).

   NativeKernelStrictOrder has the order of each map as a strict total order
   that the comparison the interpreter runs computes. That gives the premises
   NativeCxxSearch asks of an order, for each map:
   - Work::terms, std::map<std::vector<Term>, Wide, FactorOrder>
     (arithmetic.cpp), whose rows poly_fits keeps `ordered`;
   - the tables of a Builder, detail::OrderedTable<TypedTerm, _,
     TypedTermOrder> (linear.cpp), whose keys are kept strictly increasing;
   - Expression::terms, Builder::ranges_ and the coefficients of a
     certificate, detail::OrderedTable<std::uint32_t, _>, whose rows are kept
     `increasing`.
   So a search by the tree of a kernel map ends at the row where the
   interpreter's search along the rows ends, wherever the invariant of its
   rows holds. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Sorted.
From CppL Require Import NativeOrderedTable.
From CppL Require Import Syntax Normalize NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxMaps NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelInterface NativeKernelPolynomials
  NativeKernelDescriptions NativeKernelComparison NativeKernelReader NativeKernelLinearState NativeKernelLinearValues
  NativeKernelStrictOrder.
From CppL Require Import NativeCxxSearch.
From CppL Require LinearCanonical.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* A strict weak order of all keys is one of the keys that fit. *)
Lemma weak_order_of : forall K (fits : K -> Prop) (less : K -> K -> bool),
  strict_weak_order less -> weak_order K fits less.
Proof.
  intros K fits less [Ir [Tr Inc]]. split; [intros a _; exact (Ir a)|]. split.
  - intros a b c _ _ _. exact (Tr a b c).
  - intros a b c _ _ _. exact (Inc a b c).
Qed.

(* Rows sorted by a relation are sorted by any relation it implies. *)
Lemma sorted_by : forall A (R R' : A -> A -> Prop) l,
  (forall a b, R a b -> R' a b) -> StronglySorted R l -> StronglySorted R' l.
Proof.
  intros A R R' l H So. induction So as [|a l So IH Hd]; constructor; [exact IH|].
  apply Forall_forall. intros b Ib. rewrite Forall_forall in Hd. exact (H a b (Hd b Ib)).
Qed.

(* ------------------------------------------------------------------------ *)
(* Work::terms.                                                             *)

Lemma factor_weak : weak_order (list term) factors_fit flt.
Proof.
  split; [intros a _; exact (flt_irreflexive a)|]. split.
  - intros a b c _ _ _. exact (flt_trans a b c).
  - intros a b c _ _ _ Ab Ba Bc Cb.
    rewrite <- (factor_less_flt a b) in Ab. rewrite <- (factor_less_flt b a) in Ba.
    rewrite <- (factor_less_flt b c) in Bc. rewrite <- (factor_less_flt c b) in Cb.
    rewrite <- (factor_less_flt a c), <- (factor_less_flt c a).
    exact (factor_equivalence_transitive a b c Ab Ba Bc Cb).
Qed.
Lemma factor_search_order : forall refuse,
  compares_by (list term) enc_factors factors_fit flt
    (map_order (kernel refuse) (functors kernel_tables) (Some C_FactorOrder)).
Proof. intros refuse. exact (factor_map_order refuse (functors kernel_tables) factor_order_registered). Qed.

(* Monomials in factor order have sorted keys. *)
Lemma ordered_sorted : forall l, ordered l -> StronglySorted (fun x y => flt x y = true) (map fst l).
Proof.
  intros l. induction l as [|m l IH]; intros Ord; cbn [map]; [constructor|].
  destruct Ord as [Hd Ord]. constructor; [exact (IH Ord)|].
  apply Forall_forall. intros k Ik. apply in_map_iff in Ik. destruct Ik as [m' [<- Ik]]. exact (Hd m' Ik).
Qed.

(* A three-way descent through a tree of the rows of a Work, as libc++ and
   ordered_table.hpp search, ends at the slot of the key. *)
Theorem factor_tree_search : forall refuse w t l k i (Q : state -> nat * bool -> Prop) E M n,
  below n M -> tree_rows t = map factor_row l -> ordered l -> every (mono_fits w) l -> factors_fit k ->
  (forall n', n <= n' -> Q (State M n') (i + fst (slot k l), snd (slot k l))) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (tree_position (map_order (kernel refuse) (functors kernel_tables) (Some C_FactorOrder)) (enc_factors k) t i)
    Q E (State M n).
Proof.
  intros refuse w t l k i Q E M n B Rows Ord F Fk HQ HE.
  apply (wp_tree_position (list term) enc_factors factors_fit flt factor_weak _ t (map fst l) k i Q E M n
           (factor_search_order refuse) B).
  - rewrite Rows. apply factor_rows_keys.
  - exact (factor_keys_fit w l F).
  - exact Fk.
  - exact (ordered_sorted l Ord).
  - intros n' L. rewrite seat_slot. exact (HQ n' L).
  - exact HE.
Qed.

(* lower_bound and the one comparison after it, as libstdc++ searches in find
   and try_emplace, end there too. *)
Theorem factor_bound_search : forall refuse w t l k (Q : state -> nat * bool -> Prop) E M n,
  below n M -> tree_rows t = map factor_row l -> ordered l -> every (mono_fits w) l -> factors_fit k ->
  (forall n', n <= n' -> Q (State M n') (slot k l)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (bound_position (map_order (kernel refuse) (functors kernel_tables) (Some C_FactorOrder)) (enc_factors k) t)
    Q E (State M n).
Proof.
  intros refuse w t l k Q E M n B Rows Ord F Fk HQ HE.
  apply (wp_bound_position (list term) enc_factors factors_fit flt factor_weak _ t (map fst l) k Q E M n
           (factor_search_order refuse) B).
  - rewrite Rows. apply factor_rows_keys.
  - exact (factor_keys_fit w l F).
  - exact Fk.
  - exact (ordered_sorted l Ord).
  - intros n' L. rewrite seat_slot. exact (HQ n' L).
  - exact HE.
Qed.

(* ------------------------------------------------------------------------ *)
(* The tables of a Builder.                                                 *)

Lemma typed_weak : weak_order (nat * bool * term)%type key_fits key_ltb.
Proof.
  apply weak_order_of.
  exact (proj1 (total_from_equal _ key_ltb typed_less_irreflexive typed_less_transitive typed_equivalent_equal)).
Qed.
Lemma typed_search_order : forall refuse,
  compares_by (nat * bool * term)%type enc_key key_fits key_ltb
    (map_order (kernel refuse) (functors kernel_tables) (Some C_TypedTermOrder)).
Proof. intros refuse. exact (typed_map_compares refuse). Qed.

Theorem typed_tree_search : forall refuse t ks k i (Q : state -> nat * bool -> Prop) E M n,
  below n M -> map fst (tree_rows t) = map enc_key ks -> StronglySorted key_lt ks -> every key_fits ks -> key_fits k ->
  (forall n', n <= n' -> Q (State M n')
     (i + fst (seat (nat * bool * term)%type key_ltb k ks), snd (seat (nat * bool * term)%type key_ltb k ks))) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (tree_position (map_order (kernel refuse) (functors kernel_tables) (Some C_TypedTermOrder)) (enc_key k) t i)
    Q E (State M n).
Proof.
  intros refuse t ks k i Q E M n B Hm So F Fk HQ HE.
  apply (wp_tree_position (nat * bool * term)%type enc_key key_fits key_ltb typed_weak _ t ks k i Q E M n
           (typed_search_order refuse) B Hm).
  - apply every_forall. exact F.
  - exact Fk.
  - eapply sorted_by; [|exact So]. intros a b L. cbv beta. apply key_ltb_lt. exact L.
  - exact HQ.
  - exact HE.
Qed.

(* ------------------------------------------------------------------------ *)
(* Tables from uint32: the terms of an Expression, the ranges of a Builder  *)
(* and the coefficients of a certificate.                                   *)

Lemma integer_weak : weak_order Z (fun _ => True) Z.ltb.
Proof.
  apply weak_order_of.
  exact (proj1 (total_from_equal _ Z.ltb integer_less_irreflexive integer_less_transitive integer_equivalent_equal)).
Qed.
Lemma integer_search_order : forall refuse k,
  compares_by Z (VInt k) (fun _ => True) Z.ltb (map_order (kernel refuse) (functors kernel_tables) None).
Proof.
  intros refuse k x y M n _ _ _. eapply pure_weaken; [exact (natural_order_runs refuse k x y M n) | |].
  - intros c H. exact H.
  - intros e [].
Qed.

(* The keys of rows from uint32. *)
Definition index_keys (R : list (nat * Z)) : list Z := map (fun r => Z.of_nat (fst r)) R.
Lemma index_rows_keys : forall R,
  map fst (NativeKernelLinearState.enc_terms R) = map (VInt (KU 32)) (index_keys R).
Proof. intros R. unfold NativeKernelLinearState.enc_terms, index_keys. rewrite !map_map. reflexivity. Qed.
Lemma index_keys_fit : forall R, Forall (fun _ : Z => True) (index_keys R).
Proof. intros R. apply Forall_forall. intros x _. exact I. Qed.
Lemma increasing_sorted : forall R, LinearCanonical.increasing R ->
  StronglySorted (fun x y => Z.ltb x y = true) (index_keys R).
Proof.
  intros R H. unfold LinearCanonical.increasing in H. unfold index_keys.
  apply (proj1 (sorted_map_of _ _ (fun r : nat * Z => Z.of_nat (fst r)) (fun x y => Z.ltb x y = true) R)).
  eapply sorted_by; [|exact H]. intros a b L. cbv beta in L |- *. apply Z.ltb_lt. lia.
Qed.

Theorem index_tree_search : forall refuse t R v i (Q : state -> nat * bool -> Prop) E M n,
  below n M -> tree_rows t = NativeKernelLinearState.enc_terms R -> LinearCanonical.increasing R ->
  (forall n', n <= n' -> Q (State M n')
     (i + fst (seat Z Z.ltb (Z.of_nat v) (index_keys R)), snd (seat Z Z.ltb (Z.of_nat v) (index_keys R)))) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (tree_position (map_order (kernel refuse) (functors kernel_tables) None) (V_index v) t i) Q E (State M n).
Proof.
  intros refuse t R v i Q E M n B Rows Inc HQ HE.
  apply (wp_tree_position Z (VInt (KU 32)) (fun _ => True) Z.ltb integer_weak _ t (index_keys R) (Z.of_nat v) i Q E M n
           (integer_search_order refuse (KU 32)) B).
  - rewrite Rows. apply index_rows_keys.
  - apply index_keys_fit.
  - exact I.
  - exact (increasing_sorted R Inc).
  - exact HQ.
  - exact HE.
Qed.
