(* Linear constraints in canonical form: variables in increasing order, each
   once, with the total of its coefficients when that is not zero. The kernel
   keeps its systems in this form (kernel/src/linear.cpp) while the model of
   Linear.v keeps the terms as they come; a certificate for the first is one for
   the second. *)
From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Sorted.
From CppL Require Import Certificate NativeBuilderArithmetic NativeSystemTransport.
Import ListNotations.
Local Close Scope Z_scope.

(* The total coefficient of a variable. *)
Definition coeff (ts : list (nat * Z)) (v : nat) : Z :=
  fold_right (fun r acc => if Nat.eqb (fst r) v then (snd r + acc)%Z else acc) 0%Z ts.

(* Rows with increasing variables, each once. *)
Definition increasing (rows : list (nat * Z)) : Prop := StronglySorted (fun a b => (fst a < fst b)%nat) rows.

(* One more coefficient for a variable, in rows with increasing variables. *)
Fixpoint add_row (v : nat) (c : Z) (rows : list (nat * Z)) : list (nat * Z) :=
  match rows with
  | [] => [(v, c)]
  | (u, d) :: rest =>
      if Nat.ltb v u then (v, c) :: rows
      else if Nat.eqb v u then (u, (d + c)%Z) :: rest
      else (u, d) :: add_row v c rest
  end.
Definition merge_rows (ts : list (nat * Z)) : list (nat * Z) := fold_left (fun acc r => add_row (fst r) (snd r) acc) ts [].
Definition canon (ts : list (nat * Z)) : list (nat * Z) := filter (fun r => negb (Z.eqb (snd r) 0)) (merge_rows ts).
Definition canonical (c : constraint) : constraint := {| terms := canon (terms c); constant := constant c |}.
Definition canonical_pair (d : constraint * constraint) : constraint * constraint := (canonical (fst d), canonical (snd d)).
Definition canonical_system (s : system) : system :=
  {| nvars := nvars s; constraints := map canonical (constraints s); disjunctions := map canonical_pair (disjunctions s) |}.

Lemma coeff_cons : forall r ts w, coeff (r :: ts) w = ((if Nat.eqb (fst r) w then snd r else 0) + coeff ts w)%Z.
Proof. intros. unfold coeff at 1. cbn [fold_right]. fold (coeff ts w). destruct (Nat.eqb (fst r) w); lia. Qed.
Lemma coeff_nil : forall w, coeff [] w = 0%Z.
Proof. reflexivity. Qed.
Lemma coeff_app : forall l1 l2 w, coeff (l1 ++ l2)%list w = (coeff l1 w + coeff l2 w)%Z.
Proof. induction l1 as [|r l1 IH]; intros; cbn [app]; [rewrite coeff_nil; lia | rewrite !coeff_cons, IH; lia]. Qed.
Lemma coeff_negated : forall l w, coeff (map (fun vc => (fst vc, (- snd vc)%Z)) l) w = (- coeff l w)%Z.
Proof. induction l as [|r l IH]; intros; cbn [map]; [reflexivity | rewrite !coeff_cons, IH; cbn [fst snd]; destruct (Nat.eqb (fst r) w); lia]. Qed.

Lemma coeff_add_row : forall acc v c w, coeff (add_row v c acc) w = (coeff acc w + (if Nat.eqb v w then c else 0))%Z.
Proof.
  induction acc as [|[u d] acc IH]; intros v c w; cbn [add_row].
  - rewrite coeff_cons, coeff_nil. cbn [fst snd]. lia.
  - destruct (Nat.ltb_spec v u); [rewrite !coeff_cons; cbn [fst snd]; lia|].
    destruct (Nat.eqb_spec v u).
    + subst u. rewrite !coeff_cons. cbn [fst snd]. destruct (Nat.eqb v w); lia.
    + rewrite !coeff_cons, IH. cbn [fst snd]. lia.
Qed.
Lemma add_row_keys : forall acc v c x, In x (add_row v c acc) -> In (fst x) (map fst acc) \/ fst x = v.
Proof.
  induction acc as [|[u d] acc IH]; intros v c x H; cbn [add_row] in H.
  - destruct H as [<-|[]]. right. reflexivity.
  - destruct (Nat.ltb_spec v u).
    + destruct H as [<-|H]; [right; reflexivity|]. left. apply in_map, H.
    + destruct (Nat.eqb_spec v u).
      * destruct H as [<-|H]; [left; left; reflexivity | left; right; apply in_map, H].
      * destruct H as [<-|H]; [left; left; reflexivity|]. destruct (IH v c x H) as [K|K]; [left; right; exact K | right; exact K].
Qed.
Lemma add_row_increasing : forall acc v c, increasing acc -> increasing (add_row v c acc).
Proof.
  induction acc as [|[u d] acc IH]; intros v c Hr; cbn [add_row]; [repeat constructor|].
  apply StronglySorted_inv in Hr as [Hr F]. rewrite Forall_forall in F. destruct (Nat.ltb_spec v u).
  - constructor; [constructor; [exact Hr | rewrite Forall_forall; exact F]|].
    constructor; [cbn; lia|]. rewrite Forall_forall. intros x Hx. specialize (F x Hx). cbn in *. lia.
  - destruct (Nat.eqb_spec v u).
    + constructor; [exact Hr | rewrite Forall_forall; exact F].
    + constructor; [apply IH, Hr|]. rewrite Forall_forall. intros x Hx.
      destruct (add_row_keys acc v c x Hx) as [K|K]; cbn.
      * apply in_map_iff in K as [y [Ey Hy]]. specialize (F y Hy). cbn in F. lia.
      * lia.
Qed.
Lemma merge_rows_spec : forall ts acc, increasing acc ->
  increasing (fold_left (fun acc r => add_row (fst r) (snd r) acc) ts acc) /\
  forall w, coeff (fold_left (fun acc r => add_row (fst r) (snd r) acc) ts acc) w = (coeff acc w + coeff ts w)%Z.
Proof.
  induction ts as [|r ts IH]; intros acc Hr; cbn [fold_left].
  - split; [exact Hr | intros; rewrite coeff_nil; lia].
  - destruct (IH _ (add_row_increasing acc (fst r) (snd r) Hr)) as [H1 H2]. split; [exact H1|].
    intros w. rewrite H2, coeff_add_row, coeff_cons. lia.
Qed.

Lemma coeff_above : forall L w, Forall (fun r => w < fst r) L -> coeff L w = 0%Z.
Proof.
  induction L as [|r L IH]; intros w F; [reflexivity|]. apply Forall_cons_iff in F as [F1 F2].
  rewrite coeff_cons, IH by exact F2. destruct (Nat.eqb_spec (fst r) w); [lia | reflexivity].
Qed.
Lemma coeff_filter : forall L w, coeff (filter (fun r => negb (Z.eqb (snd r) 0)) L) w = coeff L w.
Proof.
  induction L as [|r L IH]; intros w; [reflexivity|]. cbn [filter]. destruct (Z.eqb_spec (snd r) 0); cbn [negb].
  - rewrite coeff_cons, IH, e. destruct (Nat.eqb (fst r) w); lia.
  - rewrite !coeff_cons, IH. reflexivity.
Qed.
Lemma increasing_filter : forall L g, increasing L -> increasing (filter g L).
Proof.
  induction L as [|r L IH]; intros g Hr; cbn [filter]; [constructor|]. apply StronglySorted_inv in Hr as [Hr F].
  destruct (g r); [constructor; [apply IH, Hr|]|apply IH, Hr].
  rewrite Forall_forall in *. intros x Hx. apply filter_In in Hx as [Hx _]. exact (F x Hx).
Qed.
(* Increasing rows of nonzero coefficients are fixed by their totals. *)
Lemma totals_unique : forall L1 L2, increasing L1 -> increasing L2 ->
  Forall (fun r => snd r <> 0%Z) L1 -> Forall (fun r => snd r <> 0%Z) L2 ->
  (forall w, coeff L1 w = coeff L2 w) -> L1 = L2.
Proof.
  induction L1 as [|[u d] L1 IH]; intros [|[u' d'] L2] S1 S2 N1 N2 C; try reflexivity.
  - apply StronglySorted_inv in S2 as [S2 F2]. apply Forall_cons_iff in N2 as [N2 _]. specialize (C u').
    rewrite coeff_nil, coeff_cons, coeff_above in C by exact F2. cbn [fst snd] in *. rewrite Nat.eqb_refl in C. lia.
  - apply StronglySorted_inv in S1 as [S1 F1]. apply Forall_cons_iff in N1 as [N1 _]. specialize (C u).
    rewrite coeff_nil, coeff_cons, coeff_above in C by exact F1. cbn [fst snd] in *. rewrite Nat.eqb_refl in C. lia.
  - apply StronglySorted_inv in S1 as [S1 F1]. apply StronglySorted_inv in S2 as [S2 F2].
    apply Forall_cons_iff in N1 as [N1 N1']. apply Forall_cons_iff in N2 as [N2 N2']. cbn [fst snd] in *.
    assert (Above : forall (L : list (nat * Z)) w x, Forall (fun r => x < fst r) L -> w <= x -> Forall (fun r => w < fst r) L)
      by (intros L w x F H; rewrite Forall_forall in *; intros y Hy; specialize (F y Hy); cbn in *; lia).
    destruct (Nat.lt_total u u') as [H|[H|H]].
    + exfalso. specialize (C u). rewrite !coeff_cons, (coeff_above L1 u F1), (coeff_above L2 u) in C
        by (apply (Above _ _ u'); [exact F2 | lia]).
      cbn [fst snd] in C. rewrite Nat.eqb_refl in C. replace (Nat.eqb u' u) with false in C by (symmetry; apply Nat.eqb_neq; lia). lia.
    + subst u'. assert (d = d').
      { specialize (C u). rewrite !coeff_cons, (coeff_above L1 u F1), (coeff_above L2 u F2) in C. cbn [fst snd] in C.
        rewrite Nat.eqb_refl in C. lia. }
      subst d'. f_equal. apply IH; auto. intros w. specialize (C w). rewrite !coeff_cons in C. cbn [fst snd] in C. lia.
    + exfalso. specialize (C u'). rewrite !coeff_cons, (coeff_above L2 u' F2), (coeff_above L1 u') in C
        by (apply (Above _ _ u); [exact F1 | lia]).
      cbn [fst snd] in C. rewrite Nat.eqb_refl in C. replace (Nat.eqb u u') with false in C by (symmetry; apply Nat.eqb_neq; lia). lia.
Qed.
Lemma nonzero_filter : forall L : list (nat * Z), Forall (fun r => snd r <> 0%Z) (filter (fun r => negb (Z.eqb (snd r) 0)) L).
Proof.
  intros L. rewrite Forall_forall. intros x Hx. apply filter_In in Hx as [_ Hx]. destruct (Z.eqb_spec (snd x) 0); [discriminate | exact n].
Qed.
(* Increasing rows with the totals of a list, the zeros dropped, are its canonical form. *)
Lemma canon_of_totals : forall R ts, increasing R -> (forall w, coeff R w = coeff ts w) ->
  filter (fun r => negb (Z.eqb (snd r) 0)) R = canon ts.
Proof.
  intros R ts HR C. unfold canon, merge_rows. destruct (merge_rows_spec ts [] ltac:(constructor)) as [M1 M2].
  apply totals_unique; try apply increasing_filter; try apply nonzero_filter; try assumption.
  intros w. rewrite !coeff_filter, M2, C, coeff_nil. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* Certificates.                                                            *)

Lemma linear_add_row : forall sg acc v c, linear sg (add_row v c acc) = (c * sg v + linear sg acc)%Z.
Proof.
  intros sg. induction acc as [|[u d] acc IH]; intros v c; cbn [add_row]; [reflexivity|].
  destruct (Nat.ltb v u); [reflexivity|]. destruct (Nat.eqb_spec v u) as [->|]; cbn [linear fold_right fst snd] in *; [unfold linear; lia|].
  fold (linear sg (add_row v c acc)). rewrite IH. unfold linear. lia.
Qed.
Lemma linear_merge : forall sg ts acc,
  linear sg (fold_left (fun acc r => add_row (fst r) (snd r) acc) ts acc) = (linear sg ts + linear sg acc)%Z.
Proof.
  intros sg. induction ts as [|r ts IH]; intros acc; cbn [fold_left]; [unfold linear; cbn; lia|].
  rewrite IH, linear_add_row. unfold linear. cbn [fold_right]. lia.
Qed.
Lemma linear_canon : forall sg ts, linear sg (canon ts) = linear sg ts.
Proof.
  intros sg ts. unfold canon, merge_rows. transitivity (linear sg (fold_left (fun acc r => add_row (fst r) (snd r) acc) ts [])).
  - generalize (fold_left (fun acc r => add_row (fst r) (snd r) acc) ts []). intros rows.
    induction rows as [|r rows IH]; [reflexivity|]. cbn [filter]. unfold linear in *. cbn [fold_right].
    destruct (Z.eqb_spec (snd r) 0) as [E|]; cbn [negb fold_right]; rewrite IH; [rewrite E|]; lia.
  - rewrite linear_merge. unfold linear at 2. cbn [fold_right]. lia.
Qed.
Lemma canonical_equiv : forall c, constraint_equiv (canonical c) c.
Proof. intros c sg. unfold Certificate.value. cbn [canonical terms constant]. rewrite linear_canon. reflexivity. Qed.

(* A certificate accepted for the canonical form is accepted for the system. *)
Theorem check_certificate_canonical : forall s k, check_certificate (canonical_system s) k = true -> check_certificate s k = true.
Proof.
  intros s k. apply certificate_transport. split; [reflexivity|]. cbn [canonical_system constraints disjunctions]. split.
  - induction (constraints s); cbn [map]; constructor; [apply canonical_equiv | assumption].
  - induction (disjunctions s); cbn [map]; constructor; [split; apply canonical_equiv | assumption].
Qed.
