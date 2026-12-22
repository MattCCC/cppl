(* std::ranges::merge requires both of its ranges to be sorted by the
   comparison it is given ([alg.merge]/2, [alg.sorting.general]/5).
   Reader::product of kernel/src/arithmetic.cpp merges the factor lists of two
   monomials by the order of terms. These are the facts that make every such
   list sorted: a single factor is, the merge of two sorted lists is, and the
   polynomials the reader builds hold no other factor lists. *)
From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Sorted Permutation.
From CppL Require Import Syntax Normalize.
From CppL Require NativeComparatorLaws.
Import ListNotations.
Local Open Scope nat_scope.

(* Sorted by the order of terms: no factor is less than itself or than one
   before it. *)
Definition sorted_factors (k : list term) : Prop :=
  forall i j x y, i <= j -> nth_error k i = Some x -> nth_error k j = Some y -> tlt y x = false.

(* x does not come after y. *)
Definition not_after (x y : term) : Prop := tlt y x = false.

Lemma not_after_same : forall x, not_after x x.
Proof. intros x. unfold not_after, tlt. rewrite NativeComparatorLaws.term_comparison_reflexive. reflexivity. Qed.

Lemma less_not_after : forall x y, tlt y x = true -> not_after y x.
Proof.
  unfold not_after, tlt. intros x y H. rewrite (NativeComparatorLaws.term_comparison_reverse x y).
  destruct (tcmp y x); try discriminate H. reflexivity.
Qed.

Lemma not_after_chain : forall x y z, not_after x y -> not_after y z -> not_after x z.
Proof.
  unfold not_after, tlt. intros x y z XY YZ.
  destruct (tcmp z x) eqn:ZX; try reflexivity.
  destruct (tcmp y x) eqn:YX; try discriminate XY.
  - apply NativeComparatorLaws.term_comparison_eq in YX. subst y. rewrite ZX in YZ. discriminate YZ.
  - assert (XY' : tcmp x y = Lt) by (rewrite (NativeComparatorLaws.term_comparison_reverse x y), YX; reflexivity).
    rewrite (NativeComparatorLaws.term_comparison_lt_trans z x y ZX XY') in YZ. discriminate YZ.
Qed.

(* The same, as a list each of whose members does not come after any later one. *)
Lemma sorted_factors_strong : forall k, sorted_factors k <-> StronglySorted not_after k.
Proof.
  induction k as [|a k IH]; split.
  - intros _. constructor.
  - intros _ i j x y _ Hi. destruct i; cbn in Hi; discriminate Hi.
  - intros H. constructor.
    + apply IH. intros i j x y L Hi Hj. exact (H (S i) (S j) x y ltac:(lia) Hi Hj).
    + apply Forall_forall. intros y Hy. apply In_nth_error in Hy as [j Hj].
      exact (H 0 (S j) a y ltac:(lia) eq_refl Hj).
  - intros H i j x y L Hi Hj. inversion H as [|? ? Hk Ha]; subst.
    destruct i as [|i], j as [|j]; cbn [nth_error] in Hi, Hj.
    + injection Hi as <-. injection Hj as <-. apply not_after_same.
    + injection Hi as <-. rewrite Forall_forall in Ha. apply Ha. exact (nth_error_In _ _ Hj).
    + lia.
    + apply IH in Hk. exact (Hk i j x y ltac:(lia) Hi Hj).
Qed.

Lemma sorted_none : sorted_factors [].
Proof. apply sorted_factors_strong. constructor. Qed.
Lemma sorted_one : forall t, sorted_factors [t].
Proof. intros t. apply sorted_factors_strong. repeat constructor. Qed.

(* What holds of every factor of two lists holds of every factor of their merge. *)
Lemma fmerge_all : forall (P : term -> Prop) xs ys, Forall P xs -> Forall P ys -> Forall P (fmerge xs ys).
Proof.
  intros P xs ys X Y. apply Forall_forall. intros z Hz.
  pose proof (fmerge_perm xs ys) as Pm. eapply Permutation_in in Hz; [|exact Pm].
  apply in_app_or in Hz as [H|H]; [rewrite Forall_forall in X; auto | rewrite Forall_forall in Y; auto].
Qed.

Lemma fmerge_sorted_strong : forall xs ys, StronglySorted not_after xs -> StronglySorted not_after ys ->
  StronglySorted not_after (fmerge xs ys).
Proof.
  induction xs as [|x xs IH]; intros ys X; [intros Y; exact Y|].
  inversion X as [|? ? Xt Xh]; subst.
  induction ys as [|y ys IHy]; intros Y; [exact X|].
  inversion Y as [|? ? Yt Yh]; subst. simpl. destruct (tlt y x) eqn:C.
  - pose proof (less_not_after x y C) as YX. constructor; [exact (IHy Yt)|].
    change (Forall (not_after y) (fmerge (x :: xs) ys)). apply fmerge_all; [|exact Yh].
    constructor; [exact YX|]. eapply Forall_impl; [|exact Xh]. intros z Hz. exact (not_after_chain y x z YX Hz).
  - constructor; [exact (IH (y :: ys) Xt Y)|]. apply fmerge_all; [exact Xh|].
    constructor; [exact C|]. eapply Forall_impl; [|exact Yh]. intros z Hz. exact (not_after_chain x y z C Hz).
Qed.

(* The merge of two sorted factor lists is sorted. *)
Theorem fmerge_sorted : forall xs ys, sorted_factors xs -> sorted_factors ys -> sorted_factors (fmerge xs ys).
Proof.
  intros xs ys X Y. apply sorted_factors_strong. apply fmerge_sorted_strong; apply sorted_factors_strong; assumption.
Qed.

(* Monomials whose factor lists are all sorted. *)
Definition sorted_keys (l : list mono) : Prop := Forall (fun kc => sorted_factors (fst kc)) l.

Lemma ins_sorted_keys : forall m k c l, sorted_factors k -> sorted_keys l -> sorted_keys (ins m k c l).
Proof.
  intros m k c l K. induction l as [|[k' c'] l IH]; intros L; cbn [ins].
  - constructor; [exact K | constructor].
  - inversion L as [|? ? Hk Hl]; subst. destruct (flist_eqb k k').
    + destruct ((c' + c) mod m =? 0)%Z; [exact Hl | constructor; [exact Hk | exact Hl]].
    + destruct (flt k k'); [constructor; [exact K | exact L] | constructor; [exact Hk | exact (IH Hl)]].
Qed.

Lemma accumulate_sorted_keys : forall m p k c, sorted_factors k -> sorted_keys (fst p) ->
  sorted_keys (fst (accumulate m p k c)).
Proof.
  intros m [l z] k c K L. unfold accumulate. destruct (c mod m =? 0)%Z; [exact L|].
  destruct k as [|t k]; [exact L|]. cbn [fst]. apply ins_sorted_keys; assumption.
Qed.

Lemma fold_accumulate_sorted : forall A (f : A -> list term) (g : A -> Z) m xs p,
  Forall (fun x => sorted_factors (f x)) xs -> sorted_keys (fst p) ->
  sorted_keys (fst (fold_left (fun acc x => accumulate m acc (f x) (g x)) xs p)).
Proof.
  intros A f g m xs. induction xs as [|x xs IH]; intros p X H; cbn [fold_left]; [exact H|].
  inversion X as [|? ? Hx Hxs]; subst. apply IH; [exact Hxs|]. apply accumulate_sorted_keys; assumption.
Qed.

(* Reader::sum keeps the factor lists it is given. *)
Theorem psum_sorted_keys : forall m into added scale, sorted_keys (fst into) -> sorted_keys (fst added) ->
  sorted_keys (fst (psum m into added scale)).
Proof.
  intros m into added scale I A. unfold psum. cbn [fst].
  apply (fold_accumulate_sorted mono fst (fun kc => (snd kc * scale)%Z)); assumption.
Qed.

Lemma each_sorted_keys : forall p, sorted_keys (fst p) -> sorted_keys (each p).
Proof.
  intros [l z] L. unfold each. cbn [fst snd]. apply Forall_app. split; [exact L|].
  destruct (z =? 0)%Z; [constructor|]. constructor; [exact sorted_none | constructor].
Qed.

(* Reader::product gives std::ranges::merge two sorted ranges at every pair of
   monomials, and keeps only merges of them. *)
Theorem pprod_sorted_keys : forall m l r, sorted_keys (fst l) -> sorted_keys (fst r) ->
  sorted_keys (fst (pprod m l r)).
Proof.
  intros m l r L R. unfold pprod.
  pose proof (each_sorted_keys l L) as EL. pose proof (each_sorted_keys r R) as ER.
  assert (G : forall xs (acc : poly), sorted_keys xs -> sorted_keys (fst acc) ->
     sorted_keys (fst (fold_left (fun acc lm =>
       fold_left (fun acc2 rm => accumulate m acc2 (fmerge (fst lm) (fst rm)) (snd lm * snd rm)%Z) (each r) acc) xs acc))).
  { induction xs as [|x xs IH]; intros acc X A; cbn [fold_left]; [exact A|].
    inversion X as [|? ? Hx Hxs]; subst. apply IH; [exact Hxs|].
    apply (fold_accumulate_sorted mono (fun rm => fmerge (fst x) (fst rm)) (fun rm => (snd x * snd rm)%Z)); [|exact A].
    eapply Forall_impl; [|exact ER]. intros rm Hr. cbv beta. apply fmerge_sorted; assumption. }
  apply G; [exact EL | exact (Forall_nil _)].
Qed.

Lemma atom_sorted_keys : forall t, sorted_keys [([t], 1%Z)].
Proof. intros t. constructor; [apply sorted_one | constructor]. Qed.

(* Every factor list of a polynomial the reader builds is sorted. *)
Theorem read_sorted_keys : forall w s t, sorted_keys (fst (read w s t)).
Proof.
  intros w s t. induction t using term_ind'; cbn [read]; try apply atom_sorted_keys.
  - match goal with |- context [same_int ?a ?b ?c ?d] => destruct (same_int a b c d) end;
      [exact (Forall_nil _) | apply atom_sorted_keys].
  - destruct ts as [|a [|b [|c ts]]]; try apply atom_sorted_keys.
    match goal with |- context [is_arith ?o && same_int ?a ?b ?c ?d] =>
      destruct (is_arith o && same_int a b c d) end; [|apply atom_sorted_keys].
    match goal with IH : Forall _ [_; _] |- _ =>
      inversion IH as [|? ? Ha Hr]; subst; inversion Hr as [|? ? Hb _]; subst end.
    destruct o; try (apply pprod_sorted_keys; assumption); apply psum_sorted_keys; assumption.
Qed.

(* Reader::product multiplies two polynomials the reader built. At every pair
   of their monomials, the two ranges it gives std::ranges::merge are sorted. *)
Theorem product_merges_sorted : forall w s a b lm rm,
  In lm (each (read w s a)) -> In rm (each (read w s b)) ->
  sorted_factors (fst lm) /\ sorted_factors (fst rm).
Proof.
  intros w s a b lm rm Il Ir.
  pose proof (each_sorted_keys _ (read_sorted_keys w s a)) as L.
  pose proof (each_sorted_keys _ (read_sorted_keys w s b)) as R.
  unfold sorted_keys in L, R. rewrite Forall_forall in L, R.
  split; [exact (L lm Il) | exact (R rm Ir)].
Qed.
