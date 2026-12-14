(* Connect the storage-level std::map model to the existing bounded
   certificate algorithm. This closes the extensional coefficient-map
   representation for the successful Farkas accumulation: map insertion
   and update retain the same coefficient for every variable, regardless
   of list order. It does not interpret the complete C++ Checker class. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeContainers Certificate NativeArithmeticCertificate.
Import ListNotations.
Local Open Scope Z_scope.

Definition coefficient_map := map_state nat Z.
Definition empty_coefficients : coefficient_map := @map_empty nat Z 0%nat.
Definition map_coefficient (m : coefficient_map) (v : nat) : Z :=
  match @map_value nat Nat.compare Z m v with Some z => z | None => 0 end.
Definition put_coefficient (m : coefficient_map) v z := @map_write nat Nat.compare Z m v z.
Definition represents_coefficients (m : coefficient_map) (xs : coeffs) :=
  forall v, map_coefficient m v = coeff_at v xs.
Lemma natural_compare_eq : forall a b, Nat.compare a b = Eq <-> a = b.
Proof. exact Nat.compare_eq_iff. Qed.
Lemma empty_coefficients_repr : represents_coefficients empty_coefficients [].
Proof. intros v. reflexivity. Qed.
Lemma map_coefficient_put_same : forall m v z, map_coefficient (put_coefficient m v z) v = z.
Proof. intros. unfold map_coefficient, put_coefficient. rewrite map_write_value by exact natural_compare_eq. reflexivity. Qed.
Lemma map_coefficient_put_other : forall m v q z, q <> v ->
  map_coefficient (put_coefficient m v z) q = map_coefficient m q.
Proof. intros. unfold map_coefficient, put_coefficient. rewrite map_write_other_value by auto using natural_compare_eq. reflexivity. Qed.
Lemma coeff_at_add_same : forall xs v a, coeff_at v (add_coeff v a xs) = coeff_at v xs + a.
Proof.
  intros xs. induction xs as [|[w b] xs IH]; intros v a; simpl.
  - rewrite Nat.eqb_refl. lia.
  - destruct (Nat.eqb w v) eqn:E; simpl; try rewrite E; [reflexivity|apply IH].
Qed.
Lemma coeff_at_add_other : forall xs v q a, q <> v -> coeff_at q (add_coeff v a xs) = coeff_at q xs.
Proof.
  intros xs. induction xs as [|[w b] xs IH]; intros v q a N; simpl.
  - assert (Nat.eqb v q = false) as E by (apply Nat.eqb_neq; congruence). now rewrite E.
  - destruct (Nat.eqb w v) eqn:E; simpl.
    + apply Nat.eqb_eq in E. subst w. assert (Nat.eqb v q = false) as E by (apply Nat.eqb_neq; congruence).
      now rewrite E.
    + destruct (Nat.eqb w q); [reflexivity|now apply IH].
Qed.
Lemma map_add_refines : forall m xs v a,
  represents_coefficients m xs ->
  represents_coefficients (put_coefficient m v (map_coefficient m v + a)) (add_coeff v a xs).
Proof.
  intros m xs v a R q. destruct (Nat.eq_dec q v) as [E|E].
  - subst q. rewrite map_coefficient_put_same, coeff_at_add_same, R. reflexivity.
  - rewrite map_coefficient_put_other, coeff_at_add_other by exact E. apply R.
Qed.

Fixpoint map_checked_terms (k : Z) (ts : coeffs) (m : coefficient_map) : option coefficient_map :=
  match ts with
  | [] => Some m
  | (v,a)::rest =>
      match checked_madd (map_coefficient m v) a k with
      | Some z => map_checked_terms k rest (put_coefficient m v z)
      | None => None end
  end.
Theorem map_checked_terms_refines : forall k ts m xs result,
  represents_coefficients m xs -> map_checked_terms k ts m = Some result ->
  exists ys, checked_terms k ts xs = Some ys /\ represents_coefficients result ys.
Proof.
  intros k ts. induction ts as [|[v a] ts IH]; intros m xs result R E; cbn [map_checked_terms] in E.
  - inversion E; subst result. exists xs. split; [reflexivity|exact R].
  - destruct (checked_madd (map_coefficient m v) a k) as [z|] eqn:C; [|discriminate].
    assert (D : checked_madd (coeff_at v xs) a k = Some z) by (rewrite <- R; exact C).
    apply checked_madd_exact in C. subst z.
    destruct (IH _ _ _ (map_add_refines _ _ _ _ R) E) as [ys [Y M]].
    rewrite (Z.mul_comm a k) in Y. exists ys. split; [cbn [checked_terms]; rewrite D; exact Y|exact M].
Qed.

Fixpoint map_checked_combination (active : list constraint) (ms : list (nat * Z))
    (m : coefficient_map) (c : Z) : option (coefficient_map * Z) :=
  match ms with
  | [] => Some (m,c)
  | (position,k)::rest =>
      if 0 <? k then match nth_error active position with
      | Some row => match map_checked_terms k (terms row) m with
          | Some m' => match checked_madd c (constant row) k with
              | Some c' => map_checked_combination active rest m' c'
              | None => None end
          | None => None end
      | None => None end else None
  end.
Theorem map_combination_refines : forall active ms m xs c out k,
  represents_coefficients m xs -> map_checked_combination active ms m c = Some (out,k) ->
  exists ys, checked_combination active ms xs c = Some (ys,k) /\ represents_coefficients out ys.
Proof.
  intros active ms. induction ms as [|[p scale] rest IH]; intros m xs c out k R E; cbn [map_checked_combination] in E.
  - inversion E; subst out k. exists xs. split; [reflexivity|exact R].
  - destruct (0 <? scale) eqn:P; [|discriminate].
    destruct (nth_error active p) as [row|] eqn:N; [|discriminate].
    destruct (map_checked_terms scale (terms row) m) as [m'|] eqn:T; [|discriminate].
    destruct (checked_madd c (constant row) scale) as [c'|] eqn:C; [|discriminate].
    destruct (map_checked_terms_refines _ _ _ _ _ R T) as [xs' [X R']].
    destruct (IH _ _ _ _ _ R' E) as [ys [Y R'']].
    exists ys. split; [cbn [checked_combination]; rewrite P,N,X,C; exact Y|exact R''].
Qed.

(* Iterate through native map nodes, as the C++ contradiction loop does. *)
Definition map_all_zero (m : coefficient_map) :=
  forallb (fun node => Z.eqb (snd (snd node)) 0) (@map_nodes nat Z m).
Lemma ordered_find_member : forall V (xs : list (nat * V)) q v,
  @ordered_find nat Nat.compare V q xs = Some v -> In (q,v) xs.
Proof.
  intros V xs. induction xs as [|[key old] xs IH]; intros q v E; simpl in E; [discriminate|].
  destruct (Nat.compare q key) eqn:C.
  - apply Nat.compare_eq_iff in C. subst key. inversion E; subst old. left. reflexivity.
  - right. eapply IH. exact E.
  - right. eapply IH. exact E.
Qed.
Lemma map_all_zero_coefficient : forall m q, map_all_zero m = true -> map_coefficient m q = 0.
Proof.
  intros m q E. unfold map_coefficient, map_value.
  destruct (@ordered_find nat Nat.compare (nat * Z) q (@map_nodes nat Z m)) as [[stamp v]|] eqn:F;
    [|reflexivity]. simpl.
  apply ordered_find_member in F. unfold map_all_zero in E. rewrite forallb_forall in E.
  specialize (E _ F). simpl in E. now apply Z.eqb_eq in E.
Qed.
Lemma coeff_at_absent : forall xs v, ~ In v (map fst xs) -> coeff_at v xs = 0.
Proof.
  intros xs. induction xs as [|[q a] xs IH]; intros v N; simpl; [reflexivity|].
  destruct (Nat.eqb q v) eqn:E.
  - apply Nat.eqb_eq in E. subst q. exfalso. apply N. left. reflexivity.
  - apply IH. intro I. apply N. right. exact I.
Qed.
Lemma coeff_at_zero_all : forall xs,
  NoDup (map fst xs) -> (forall v, coeff_at v xs = 0) -> all_zero xs = true.
Proof.
  intros xs. induction xs as [|[v a] xs IH]; intros U E; [reflexivity|].
  cbn [map fst] in U. inversion U as [|q qs N D]; subst.
  pose proof (E v) as H. simpl in H. rewrite Nat.eqb_refl in H. subst a.
  cbn [all_zero forallb snd Z.eqb andb]. apply IH; [exact D|].
  intro q. destruct (Nat.eq_dec q v) as [Q|Q].
  - subst q. now apply coeff_at_absent.
  - specialize (E q). simpl in E. assert (Nat.eqb v q = false) as B by (apply Nat.eqb_neq; congruence).
    rewrite B in E. exact E.
Qed.
Lemma checked_terms_unique : forall k ts xs ys,
  NoDup (map fst xs) -> checked_terms k ts xs = Some ys -> NoDup (map fst ys).
Proof.
  intros k ts. induction ts as [|[v a] ts IH]; intros xs ys D E; cbn [checked_terms] in E.
  - inversion E; subst. exact D.
  - destruct (checked_madd (coeff_at v xs) a k); [|discriminate].
    exact (IH _ _ (add_coeff_unique xs v (k*a) D) E).
Qed.
Lemma checked_combination_unique : forall active ms xs c ys k,
  NoDup (map fst xs) -> checked_combination active ms xs c = Some (ys,k) -> NoDup (map fst ys).
Proof.
  intros active ms. induction ms as [|[p scale] rest IH]; intros xs c ys k D E; cbn [checked_combination] in E.
  - inversion E; subst. exact D.
  - destruct (0 <? scale); [|discriminate]. destruct (nth_error active p) as [row|]; [|discriminate].
    destruct (checked_terms scale (terms row) xs) as [xs'|] eqn:T; [|discriminate].
    destruct (checked_madd c (constant row) scale) as [c'|]; [|discriminate].
    eapply IH; [eapply checked_terms_unique; eauto|exact E].
Qed.
Definition map_farkas (active : list constraint) (ms : list (nat * Z)) : bool :=
  match ms with [] => false | _ => increasing (map fst ms) &&
    match map_checked_combination active ms empty_coefficients 0 with
    | Some (m,k) => map_all_zero m && (0 <? k)
    | None => false end end.
Theorem map_farkas_refines : forall active ms,
  map_farkas active ms = true -> native_farkas active ms = true.
Proof.
  intros active [|pair rest] E; [discriminate|]. unfold map_farkas in E.
  apply andb_true_iff in E as [I E].
  destruct (map_checked_combination active (pair::rest) empty_coefficients 0) as [[m k]|] eqn:C; [|discriminate].
  apply andb_true_iff in E as [Z P].
  destruct (map_combination_refines _ _ _ _ _ _ _ empty_coefficients_repr C) as [xs [X R]].
  pose proof (checked_combination_unique active (pair::rest) [] 0 xs k (NoDup_nil _) X) as D.
  assert (all_zero xs = true) as A.
  { apply coeff_at_zero_all; [exact D|]. intro v. rewrite <- R. now apply map_all_zero_coefficient. }
  unfold native_farkas. now rewrite I,X,A,P.
Qed.
Corollary map_farkas_exact_checker : forall active ms,
  map_farkas active ms = true -> farkas active ms = true.
Proof. intros. apply native_farkas_refines. now apply map_farkas_refines. Qed.

Example map_farkas_cancellation : map_farkas
  [{| terms := [(0%nat,1)]; constant := 0 |}; {| terms := [(0%nat,-1)]; constant := 1 |}]
  [(0%nat,1);(1%nat,1)] = true.
Proof. vm_compute. reflexivity. Qed.
Example map_farkas_overflow : map_farkas
  [{| terms := []; constant := 2^126 |}] [(0%nat,2)] = false.
Proof. vm_compute. reflexivity. Qed.
