(* std::ranges::merge on ranges that are not sorted by the comparison it is
   given has no meaning ([alg.merge]/2, [alg.sorting.general]/5), and
   NativeCxxMachine.merge has none: before it merges it runs the test
   `sorted_range` on each range. These are the facts about that test, for any
   comparison whatever.

   sorted_range_leaves: the test ends in the store and at the counter it
     started from, or without a store. Its comparisons leave nothing behind.
   sorted_range_all_pairs: it passes exactly when every pair i <= j of the
     range passes: element j is said not to come before element i, or that
     comparison found no storage (passed_pair).
   merge_sorted: on ranges that pass, the merge is the algorithm alone
     (`merge_unchecked`, which is what `merge` was before it tested).
   merge_requires: a merge that returned or threw passed both tests.
   The examples: ranges that are not sorted have no meaning (2 before 1, a
     pair far apart under a comparison that is no order, an element before
     itself), sorted ranges merge and the test moves no counter, and a
     comparison that is refused storage leaves its pair unexamined.
   wp_sorted_range: the rule by which a proof shows that a test passes. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxLogic.
Import ListNotations.
Local Open Scope exec_scope.

(* The algorithm alone: what `merge` does once both ranges have passed. *)
Definition merge_unchecked (refuse : platform) (less : place -> place -> exec bool) (a b out : rv) : exec rv :=
  match a, b, out with
  | RLoc p, RLoc q, RVal (VPtr (Some o)) =>
      x <- load p ; y <- load q ; z <- load o ;
      match x, y, z with
      | VVec _ xs, VVec _ ys, VVec t zs =>
          r <- merged (S (List.length xs + List.length ys)) less p q 0 0 xs ys ;
          push_all refuse o r ;; ret (RVal VUnit)
      | _, _, _ => undefined
      end
  | _, _, _ => undefined
  end.

(* ------------------------------------------------------------------------ *)
(* The test leaves nothing behind.                                           *)

(* A computation that ends in the state it started from, or without a store. *)
Definition as_found (t : exec unit) : Prop :=
  forall d s o, t d s = Some o -> o = Returned s tt \/ o = Undefined \/ o = Terminated.

Lemma not_before_as_found : forall c, as_found (not_before c).
Proof.
  intros c d s o H. unfold not_before in H.
  destruct (c d s) as [[t [|]|t e| |]|]; [| | destruct (storage_failure e) | | |discriminate H]; injection H as <-; auto.
Qed.

(* What such a computation does to the one after it. *)
Lemma after_test : forall A (t : exec unit) (m : exec A) d s, as_found t ->
  (t d s = Some (Returned s tt) /\ (t ;; m) d s = m d s) \/
  (t d s = Some Undefined /\ (t ;; m) d s = Some Undefined) \/
  (t d s = Some Terminated /\ (t ;; m) d s = Some Terminated) \/
  (t d s = None /\ (t ;; m) d s = None).
Proof.
  intros A t m d s T. unfold chain. destruct (t d s) as [o|] eqn:E; [|right; right; right; split; reflexivity].
  destruct (T _ _ _ E) as [->|[->| ->]]; [left | right; left | right; right; left]; split; reflexivity.
Qed.
Lemma passed_then : forall A (t : exec unit) (m : exec A) d s, t d s = Some (Returned s tt) -> (t ;; m) d s = m d s.
Proof. intros A t m d s H. unfold chain. rewrite H. reflexivity. Qed.
Lemma tested_then : forall A (t : exec unit) (m : exec A) d s o, as_found t -> (t ;; m) d s = Some o ->
  o <> Undefined -> o <> Terminated -> t d s = Some (Returned s tt) /\ m d s = Some o.
Proof.
  intros A t m d s o T H N N'. destruct (after_test _ t m d s T) as [[P E]|[[_ E]|[[_ E]|[_ E]]]]; rewrite E in H;
    [split; assumption | congruence | congruence | discriminate H].
Qed.
Lemma then_as_found : forall t u, as_found t -> as_found u -> as_found (t ;; u).
Proof.
  intros t u T U d s o H. destruct (after_test _ t u d s T) as [[_ E]|[[_ E]|[[_ E]|[_ E]]]]; rewrite E in H.
  - exact (U _ _ _ H).
  - injection H as <-. auto.
  - injection H as <-. auto.
  - discriminate H.
Qed.
Lemma before_none_as_found : forall less p j count i, as_found (before_none less p j i count).
Proof.
  intros less p j count. induction count as [|count IH]; intros i; cbn [before_none].
  - intros d s o H. unfold ret in H. injection H as <-. auto.
  - apply then_as_found; [apply not_before_as_found | apply IH].
Qed.
Theorem sorted_range_leaves : forall less p n, as_found (sorted_range less p n).
Proof.
  intros less p n. induction n as [|n IH]; cbn [sorted_range].
  - intros d s o H. unfold ret in H. injection H as <-. auto.
  - apply then_as_found; [exact IH | apply before_none_as_found].
Qed.

(* ------------------------------------------------------------------------ *)
(* The test is the requirement: every pair, in whatever order it asks.       *)

(* Element j passes against element i: it is said not to come before it, or
   that comparison found no storage. *)
Definition pair_passes (less : place -> place -> exec bool) (p : place) (d : nat) (s : state) (i j : nat) : Prop :=
  not_before (comes_before less p j i) d s = Some (Returned s tt).

Lemma before_none_pairs : forall less p j count i d s,
  before_none less p j i count d s = Some (Returned s tt) <-> forall k, i <= k < i + count -> pair_passes less p d s k j.
Proof.
  intros less p j count. induction count as [|count IH]; intros i d s; cbn [before_none].
  - split; [intros _ k K; lia | intros _; reflexivity].
  - destruct (after_test _ (not_before (comes_before less p j i)) (before_none less p j (S i) count) d s
                (not_before_as_found _)) as [[P E]|[[P E]|[[P E]|[P E]]]]; rewrite E.
    + rewrite IH. split.
      * intros H k K. destruct (Nat.eq_dec k i) as [->|D]; [exact P | apply H; lia].
      * intros H k K. apply H. lia.
    + split; [discriminate|]. intros H. specialize (H i ltac:(lia)). unfold pair_passes in H. rewrite P in H. discriminate H.
    + split; [discriminate|]. intros H. specialize (H i ltac:(lia)). unfold pair_passes in H. rewrite P in H. discriminate H.
    + split; [discriminate|]. intros H. specialize (H i ltac:(lia)). unfold pair_passes in H. rewrite P in H. discriminate H.
Qed.
Theorem sorted_range_all_pairs : forall less p n d s,
  sorted_range less p n d s = Some (Returned s tt) <-> forall i j, i <= j -> j < n -> pair_passes less p d s i j.
Proof.
  intros less p n d s. induction n as [|n IH]; cbn [sorted_range].
  - split; [intros _ i j _ L; lia | intros _; reflexivity].
  - destruct (after_test _ (sorted_range less p n) (before_none less p n 0 (S n)) d s (sorted_range_leaves _ _ _))
      as [[P E]|[[P E]|[[P E]|[P E]]]]; rewrite E.
    + rewrite before_none_pairs. split.
      * intros H i j Lij Lj. destruct (Nat.eq_dec j n) as [->|D]; [apply H; lia | apply (proj1 IH P); lia].
      * intros H k K. apply H; lia.
    + split; [discriminate|]. intros H. rewrite (proj2 IH) in P; [discriminate P | intros i j Lij Lj; apply H; lia].
    + split; [discriminate|]. intros H. rewrite (proj2 IH) in P; [discriminate P | intros i j Lij Lj; apply H; lia].
    + split; [discriminate|]. intros H. rewrite (proj2 IH) in P; [discriminate P | intros i j Lij Lj; apply H; lia].
Qed.
(* One pair out of order: the test has no meaning, whatever the depth, or the
   comparison of a pair asked about before it has terminated. *)
Theorem unsorted_fails : forall less p n d s i j t,
  i <= j -> j < n -> comes_before less p j i d s = Some (Returned t true) ->
  forall o, sorted_range less p n d s = Some o -> o = Undefined \/ o = Terminated.
Proof.
  intros less p n d s i j t Lij Lj C o H. destruct (sorted_range_leaves _ _ _ _ _ _ H) as [->|]; [|assumption].
  pose proof (proj1 (sorted_range_all_pairs less p n d s) H i j Lij Lj) as P.
  unfold pair_passes, not_before in P. rewrite C in P. discriminate P.
Qed.

(* The comparison of a pair is the comparison of the two elements where they
   are in the vector. *)
Lemma range_cell : forall M p v, fetch M p = Some v -> exists c, lookup (root p) M = Some c /\ current p c = true.
Proof.
  intros M p v F. unfold fetch in F. destruct (lookup (root p) M) as [c|]; [|discriminate]. exists c. split; [reflexivity|].
  destruct (current p c); [reflexivity | discriminate].
Qed.
Lemma part_at : forall p st d s c, lookup (root p) (memory s) = Some c -> current p c = true ->
  part p st d s = Some (Returned s (extend (generation c) p st)).
Proof. intros p st d s c L C. unfold part. rewrite L, C. reflexivity. Qed.
Lemma comes_before_at : forall less p j i d s c, lookup (root p) (memory s) = Some c -> current p c = true ->
  comes_before less p j i d s = less (extend (generation c) p (PIdx j)) (extend (generation c) p (PIdx i)) d s.
Proof.
  intros less p j i d s c L C. unfold comes_before, chain.
  rewrite (part_at p (PIdx j) d s c L C). cbv beta iota. rewrite (part_at p (PIdx i) d s c L C). reflexivity.
Qed.
(* A pair that passed: the comparison of its elements returned false or found
   no storage. *)
Theorem passed_pair : forall less p d s t xs c i j,
  fetch (memory s) p = Some (VVec t xs) -> lookup (root p) (memory s) = Some c -> pair_passes less p d s i j ->
  match less (extend (generation c) p (PIdx j)) (extend (generation c) p (PIdx i)) d s with
  | Some (Returned _ false) => True
  | Some (Raised _ e) => storage_failure e = true
  | _ => False
  end.
Proof.
  intros less p d s t xs c i j F L P. destruct (range_cell _ _ _ F) as (c' & L' & C). rewrite L in L'. injection L' as <-.
  unfold pair_passes, not_before in P. rewrite (comes_before_at less p j i d s c L C) in P.
  destruct (less _ _ d s) as [[u [|]|u e| |]|]; try discriminate P; [exact I|].
  destruct (storage_failure e); [reflexivity | discriminate P].
Qed.

(* ------------------------------------------------------------------------ *)
(* The merge with the test and the merge without it.                         *)

(* The vector a range names passes the test. *)
Definition range_passes (less : place -> place -> exec bool) (r : rv) (d : nat) (s : state) : Prop :=
  match r with
  | RLoc p => forall t xs, fetch (memory s) p = Some (VVec t xs) -> sorted_range less p (List.length xs) d s = Some (Returned s tt)
  | _ => True
  end.

Lemma chain_equal : forall A B (m : exec A) (f g : A -> exec B) d s,
  (forall t a, m d s = Some (Returned t a) -> f a d t = g a d t) -> chain m f d s = chain m g d s.
Proof.
  intros A B m f g d s H. unfold chain. destruct (m d s) as [[t a|t e| |]|] eqn:E; try reflexivity. apply H. reflexivity.
Qed.
Lemma load_returns : forall p d s t v, load p d s = Some (Returned t v) -> t = s /\ fetch (memory s) p = Some v.
Proof.
  intros p d s t v. unfold load. destruct (fetch (memory s) p) as [[]|]; intros H; try discriminate H;
    injection H as <- <-; split; reflexivity.
Qed.
Lemma load_then : forall A p (k : value -> exec A) d s o, chain (load p) k d s = Some o -> o <> Undefined ->
  exists v, fetch (memory s) p = Some v /\ k v d s = Some o.
Proof.
  intros A p k d s o. unfold chain, load. destruct (fetch (memory s) p) as [[]|]; intros H N;
    first [congruence | eexists; split; [reflexivity | exact H]].
Qed.

(* (a) On ranges that pass, the merge is the algorithm alone. *)
Theorem merge_sorted : forall refuse less a b out d s,
  range_passes less a d s -> range_passes less b d s ->
  merge refuse less a b out d s = merge_unchecked refuse less a b out d s.
Proof.
  intros refuse less a b out d s Pa Pb. unfold merge, merge_unchecked.
  destruct a as [|p|]; try reflexivity. destruct b as [|q|]; try reflexivity.
  destruct out as [v| |]; try reflexivity. destruct v; try reflexivity.
  lazymatch goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [o|]; [|reflexivity] end.
  apply chain_equal. intros t x Lx. apply load_returns in Lx as [-> Fx].
  apply chain_equal. intros t y Ly. apply load_returns in Ly as [-> Fy].
  apply chain_equal. intros t z Lz. apply load_returns in Lz as [-> _].
  destruct x; try reflexivity. destruct y; try reflexivity. destruct z; try reflexivity.
  rewrite (passed_then _ _ _ _ _ (Pa _ _ Fx)), (passed_then _ _ _ _ _ (Pb _ _ Fy)). reflexivity.
Qed.
(* A merge that returned or threw passed both tests. *)
Theorem merge_requires : forall refuse less a b out d s o,
  merge refuse less a b out d s = Some o -> o <> Undefined -> o <> Terminated ->
  range_passes less a d s /\ range_passes less b d s.
Proof.
  intros refuse less a b out d s o H N N'. unfold merge in H.
  destruct a as [|p|]; try (unfold undefined in H; congruence). destruct b as [|q|]; try (unfold undefined in H; congruence).
  destruct out as [v| |]; try (unfold undefined in H; congruence). destruct v; try (unfold undefined in H; congruence).
  lazymatch type of H with context [match ?x with Some _ => _ | None => _ end] =>
    destruct x as [r|]; [|unfold undefined in H; congruence] end.
  apply load_then in H as (x & Fx & H); [|exact N]. apply load_then in H as (y & Fy & H); [|exact N].
  apply load_then in H as (z & _ & H); [|exact N].
  destruct x; try (unfold undefined in H; congruence). destruct y; try (unfold undefined in H; congruence).
  destruct z; try (unfold undefined in H; congruence).
  apply tested_then in H as [Px H]; [|apply sorted_range_leaves | exact N | exact N'].
  apply tested_then in H as [Py _]; [|apply sorted_range_leaves | exact N | exact N'].
  split; intros t' xs' F'; [rewrite Fx in F' | rewrite Fy in F']; injection F' as <- <-; assumption.
Qed.
(* So a merge of a range with one pair out of order neither returns nor
   throws. *)
Theorem merge_unsorted : forall refuse less p b out d s t xs i j u,
  fetch (memory s) p = Some (VVec t xs) -> i <= j -> j < List.length xs ->
  comes_before less p j i d s = Some (Returned u true) ->
  forall o, merge refuse less (RLoc p) b out d s = Some o -> o = Undefined \/ o = Terminated.
Proof.
  intros refuse less p b out d s t xs i j u F Lij Lj C o H.
  destruct o as [w r|w e| |]; try (left; reflexivity); try (right; reflexivity);
    (destruct (merge_requires _ _ _ _ _ _ _ _ H ltac:(discriminate) ltac:(discriminate)) as [P _];
     destruct (unsorted_fails _ _ _ _ _ _ _ _ Lij Lj C _ (P _ _ F)) as [U|U]; discriminate U).
Qed.

(* ------------------------------------------------------------------------ *)
(* The rule of the test.                                                     *)

Lemma wp_not_before : forall c (Q : state -> unit -> Prop) E s,
  wp c (fun _ b => b = false) (fun _ e => only_allocation e) s -> Q s tt -> wp (not_before c) Q E s.
Proof.
  intros c Q E s [o [[n R] H]] HQ. destruct o as [t b|t e| |]; try contradiction; exists (Returned s tt); (split; [|exact HQ]);
    exists n; intros d L; unfold not_before; rewrite (R d L).
  - subst b. reflexivity.
  - unfold only_allocation in H. rewrite H. reflexivity.
Qed.
Lemma wp_before_none : forall less p j count i (Q : state -> unit -> Prop) E s,
  (forall k, i <= k < i + count -> wp (comes_before less p j k) (fun _ c => c = false) (fun _ e => only_allocation e) s) ->
  Q s tt -> wp (before_none less p j i count) Q E s.
Proof.
  intros less p j count. induction count as [|count IH]; intros i Q E s H HQ; cbn [before_none]; [apply wp_ret, HQ|].
  apply wp_chain. apply wp_not_before; [apply H; lia|]. apply IH; [intros k K; apply H; lia | exact HQ].
Qed.
(* Every pair is in order wherever its comparison returns: the test passes,
   and the store and the counter are as they were. *)
Theorem wp_sorted_range : forall less p n (Q : state -> unit -> Prop) E s,
  (forall i j, i <= j -> j < n -> wp (comes_before less p j i) (fun _ c => c = false) (fun _ e => only_allocation e) s) ->
  Q s tt -> wp (sorted_range less p n) Q E s.
Proof.
  intros less p n. induction n as [|n IH]; intros Q E s H HQ; cbn [sorted_range]; [apply wp_ret, HQ|].
  apply wp_chain. apply IH; [intros i j Lij Lj; apply H; lia|]. apply wp_before_none; [intros k K; apply H; lia | exact HQ].
Qed.

(* ------------------------------------------------------------------------ *)
(* Examples. Three vectors of numbers in the cells 0, 1 and 2: the two
   ranges and the vector the merge appends to. *)
Definition number_vector (zs : list Z) : value := VVec (RInt (KU 32)) (map (VInt (KU 32)) zs).
Definition two_ranges (xs ys : list Z) : heap :=
  [(2, Cell 0 (number_vector [])); (1, Cell 0 (number_vector ys)); (0, Cell 0 (number_vector xs))].
Definition merging (E : platform) (less : place -> place -> exec bool) : exec rv :=
  merge E less (RLoc (at_cell 0)) (RLoc (at_cell 1)) (RVal (VPtr (Some (at_cell 2)))).
Definition merging_unchecked (E : platform) (less : place -> place -> exec bool) : exec rv :=
  merge_unchecked E less (RLoc (at_cell 0)) (RLoc (at_cell 1)) (RVal (VPtr (Some (at_cell 2)))).
(* A comparison of the numbers at two places by a relation on them, and one
   that asks for storage before it answers, as a comparison of the kernel
   asks for the text of a description. *)
Definition by_numbers (r : Z -> Z -> bool) : place -> place -> exec bool := fun a b =>
  x <- load a ; y <- load b ;
  match x, y with VInt _ u, VInt _ v => ret (r u v) | _, _ => undefined end.
Definition costly (E : platform) (r : Z -> Z -> bool) : place -> place -> exec bool := fun a b =>
  acquire E [Text 16] ;; by_numbers r a b.
(* No order: 1 is before 3 and nothing else is before anything. *)
Definition one_before_three (u v : Z) : bool := Z.eqb u 1 && Z.eqb v 3.

(* (b) 2 and then 1 under <: the range is not sorted and the merge has no
   meaning. *)
Theorem unsorted_undefined : forall d,
  merging plain_platform (by_numbers Z.ltb) d (State (two_ranges [2; 1]%Z [3]%Z) 3) = Some Undefined.
Proof. intros d. reflexivity. Qed.
(* The algorithm alone gives the same ranges an outcome, which is what the
   test is for. *)
Theorem unchecked_merges_unsorted : forall d,
  merging_unchecked plain_platform (by_numbers Z.ltb) d (State (two_ranges [2; 1]%Z [3]%Z) 3) =
    Some (Returned (State [(2, Cell 3 (number_vector [2; 1; 3]%Z)); (1, Cell 0 (number_vector [3]%Z));
                           (0, Cell 0 (number_vector [2; 1]%Z))] 6) (RVal VUnit)).
Proof. intros d. reflexivity. Qed.
(* 3, 5 and 1: each element is in order with itself and with the next one,
   and the last comes before the first. Pairs next to each other are not
   enough for a comparison that is no order. *)
Theorem distant_pair_undefined : forall d,
  merging plain_platform (by_numbers one_before_three) d (State (two_ranges [3; 5; 1]%Z []) 3) = Some Undefined.
Proof. intros d. reflexivity. Qed.
(* One element under <=: it comes before itself, the case n = 0 of
   [alg.sorting.general]/5. *)
Theorem reflexive_pair_undefined : forall d,
  merging plain_platform (by_numbers Z.leb) d (State (two_ranges [1]%Z []) 3) = Some Undefined.
Proof. intros d. reflexivity. Qed.
(* Sorted ranges merge. The comparison asks for storage each time: the two
   comparisons of the algorithm and the three appends move the counter from 3
   to 8, and the four comparisons of the tests move it not at all. *)
Theorem sorted_merges : forall d,
  let merged_store := State [(2, Cell 3 (number_vector [1; 2; 3]%Z)); (1, Cell 0 (number_vector [2]%Z));
                             (0, Cell 0 (number_vector [1; 3]%Z))] 8 in
  merging plain_platform (costly plain_platform Z.ltb) d (State (two_ranges [1; 3]%Z [2]%Z) 3) =
    Some (Returned merged_store (RVal VUnit)) /\
  merging_unchecked plain_platform (costly plain_platform Z.ltb) d (State (two_ranges [1; 3]%Z [2]%Z) 3) =
    Some (Returned merged_store (RVal VUnit)).
Proof. intros d. split; reflexivity. Qed.
(* What the test does not see. Where the comparison gets its storage, 2
   before 1 has no meaning. On a platform that refuses every request the
   comparisons of the test say nothing, no pair is examined, and the merge
   throws as its own first comparison does. A proof about every platform
   cannot rest on this: it has to treat the comparison that returns. *)
Theorem refused_comparison_unexamined : forall d,
  merging plain_platform (costly plain_platform Z.ltb) d (State (two_ranges [2; 1]%Z [3]%Z) 3) = Some Undefined /\
  merging (example_platform true) (costly (example_platform true) Z.ltb) d (State (two_ranges [2; 1]%Z [3]%Z) 3) =
    Some (Raised (State (two_ranges [2; 1]%Z [3]%Z) 4) AllocationFailure).
Proof. intros d. split; reflexivity. Qed.
