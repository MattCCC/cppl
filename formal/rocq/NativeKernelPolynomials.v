(* The objects of the polynomials of kernel/src/arithmetic.cpp, and the facts
   about Normalize's polynomials that running that source needs. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Normalize NativeTypeAdmission NativeCxxSyntax NativeCxxValue NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees.
From CppL Require NativeComparatorLaws NativeTermIdentity.
Import ListNotations.
Local Open Scope string_scope.

Abbreviation C_Monomial := ltac:(kernel_symbol "Monomial") (only parsing).
Abbreviation C_Polynomial := ltac:(kernel_symbol "Polynomial") (only parsing).
Abbreviation C_Work := ltac:(kernel_symbol "Work") (only parsing).
Abbreviation C_Reader := ltac:(kernel_symbol "Reader") (only parsing).
Abbreviation C_FactorOrder := ltac:(kernel_symbol "FactorOrder") (only parsing).
Abbreviation F_factors := ltac:(kernel_symbol "factors") (only parsing).
Abbreviation F_coefficient := ltac:(kernel_symbol "coefficient") (only parsing).
Abbreviation F_monomials := ltac:(kernel_symbol "monomials") (only parsing).
Abbreviation F_type_ := ltac:(kernel_symbol "type_") (only parsing).
Abbreviation F_limits_ := ltac:(kernel_symbol "limits_") (only parsing).
Abbreviation F_steps_ := ltac:(kernel_symbol "steps_") (only parsing).

(* A monomial, a polynomial, and a polynomial being built, whose monomials are
   the rows of a map in factor order. *)
Definition enc_factors (k : list term) : value := VVec (RClass C_Term) (map enc_of_term k).
Definition enc_monomial (m : mono) : value :=
  VObj C_Monomial [(F_factors, enc_factors (fst m)); (F_coefficient, V_wide (snd m))].
Definition enc_polynomial (w : nat) (s : bool) (p : poly) : value :=
  VObj C_Polynomial [(F_type, V_int w s); (F_monomials, VVec (RClass C_Monomial) (map enc_monomial (fst p)));
                     (F_constant, V_wide (snd p))].
Definition factor_row (m : mono) : value * value := (enc_factors (fst m), V_wide (snd m)).
Definition enc_terms (l : list mono) : value :=
  VMap (Some C_FactorOrder) (RVec (RClass C_Term)) (RInt (KI 128)) (map factor_row l).
Definition enc_work (w : nat) (s : bool) (p : poly) : value :=
  VObj C_Work [(F_type, V_int w s); (F_terms, enc_terms (fst p)); (F_constant, V_wide (snd p))].

(* What a coefficient of the type can be: a residue at a machine type, an
   integer of magnitude at most 2^127 - 1 at @Z. *)
Definition coefficient_range (w : nat) (c : Z) : Prop :=
  match w with O => (- (2 ^ 127 - 1) <= c <= 2 ^ 127 - 1)%Z | S _ => (0 <= c < 2 ^ Z.of_nat w)%Z end.
Definition mono_fits (w : nat) (m : mono) : Prop :=
  fst m <> [] /\ fits_size (List.length (fst m)) /\ every term_fits (fst m) /\ snd m <> 0%Z /\ coefficient_range w (snd m).
(* Monomials in strict factor order, as the rows of a map are. *)
Fixpoint ordered (l : list mono) : Prop :=
  match l with
  | [] => True
  | m :: l' => (forall m', In m' l' -> flt (fst m) (fst m') = true) /\ ordered l'
  end.
Definition poly_fits (w : nat) (p : poly) : Prop :=
  ordered (fst p) /\ every (mono_fits w) (fst p) /\ fits_size (List.length (fst p)) /\ coefficient_range w (snd p).

Lemma coefficient_range_mod : forall w c, (1 <= w <= 64)%nat -> coefficient_range w (c mod 2 ^ Z.of_nat w)%Z.
Proof.
  intros [|w] c H; [lia|]. cbn [coefficient_range]. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.
Lemma coefficient_range_wide : forall w c, (w <= 64)%nat -> coefficient_range w c -> fits_wide c.
Proof.
  intros [|w] c H R; unfold fits_wide; cbn [coefficient_range] in R; [lia|].
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat (S w)) 64 ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma coefficient_range_small : forall w c, (1 <= w)%nat -> coefficient_range w c -> (c mod tmod w)%Z = c.
Proof.
  intros [|w] c H R; [lia|]. cbn [coefficient_range tmod] in *. unfold modulus. apply Z.mod_small. exact R.
Qed.
Lemma coefficient_range_unbounded : forall c, (c mod tmod 0)%Z = c.
Proof. intros. cbn [tmod]. apply Z.mod_0_r. Qed.
Lemma coefficient_range_exact : forall w c, coefficient_range w c -> (c mod tmod w)%Z = c.
Proof. intros [|w] c R; [apply coefficient_range_unbounded | apply coefficient_range_small; [lia | exact R]]. Qed.

(* Factor order is a strict total order of factor lists. *)
Lemma flt_irreflexive : forall k, flt k k = false.
Proof.
  intros k. destruct (flt k k) eqn:E; [|reflexivity]. apply NativeComparatorLaws.factor_order_exact in E.
  rewrite (proj2 (NativeComparatorLaws.factor_key_eq k k) eq_refl) in E. discriminate.
Qed.
Lemma flt_asymmetric : forall a b, flt a b = true -> flt b a = false.
Proof.
  intros a b E. apply NativeComparatorLaws.factor_order_exact in E. destruct (flt b a) eqn:F; [|reflexivity].
  apply NativeComparatorLaws.factor_order_exact in F. pose proof (NativeComparatorLaws.factor_key_reverse a b) as R.
  rewrite E, F in R. discriminate.
Qed.
Lemma flt_total : forall a b, a <> b -> flt a b = false -> flt b a = true.
Proof.
  intros a b N F. apply NativeComparatorLaws.factor_order_exact.
  destruct (NativeComparatorLaws.factor_key_cmp a b) eqn:C.
  - apply NativeComparatorLaws.factor_key_eq in C. contradiction.
  - apply NativeComparatorLaws.factor_order_exact in C. congruence.
  - pose proof (NativeComparatorLaws.factor_key_reverse b a) as R. rewrite C in R. exact R.
Qed.
Lemma flt_trans : forall a b c, flt a b = true -> flt b c = true -> flt a c = true.
Proof.
  intros a b c E F. apply NativeComparatorLaws.factor_order_exact in E, F. apply NativeComparatorLaws.factor_order_exact.
  pose proof (NativeComparatorLaws.factor_key_chain a b c) as C. rewrite E, F in C. exact C.
Qed.
Lemma flist_eqb_iff : forall a b, flist_eqb a b = true <-> a = b.
Proof.
  intros a b. split; [apply flist_eqb_eq|]. intros ->. induction b as [|x b IH]; [reflexivity|].
  cbn [flist_eqb]. rewrite IH, andb_true_r. apply NativeTermIdentity.term_eqb_exact. reflexivity.
Qed.

(* Where std::map's search puts a key among rows in factor order: the number of
   rows before it, and whether the row there has the key. *)
Fixpoint slot (k : list term) (l : list mono) : nat * bool :=
  match l with
  | [] => (0%nat, false)
  | m :: l' => if flt (fst m) k then (S (fst (slot k l')), snd (slot k l')) else (0%nat, negb (flt k (fst m)))
  end.
Lemma slot_bound : forall k l, (fst (slot k l) <= List.length l)%nat.
Proof. intros k l. induction l as [|m l IH]; cbn [slot List.length fst]; [lia|]. destruct (flt (fst m) k); cbn [fst]; lia. Qed.
Lemma slot_found : forall k l, snd (slot k l) = true ->
  exists c, nth_error l (fst (slot k l)) = Some (k, c).
Proof.
  intros k l. induction l as [|[k' c'] l IH]; cbn [slot fst snd]; [discriminate|].
  destruct (flt k' k) eqn:E; cbn [fst snd].
  - intros F. destruct (IH F) as [c H]. exists c. exact H.
  - intros F. destruct (flist_eqb k k') eqn:Q; [apply flist_eqb_iff in Q; subst k'; exists c'; reflexivity|].
    assert (N : k <> k') by (intros Ek; apply flist_eqb_iff in Ek; congruence).
    apply negb_true_iff in F. pose proof (flt_total _ _ N F). congruence.
Qed.

(* Insertion in terms of the slot. *)
Definition at_slot (m : Z) (k : list term) (c : Z) (l : list mono) : list mono :=
  let j := fst (slot k l) in
  if snd (slot k l) then
    match nth_error l j with
    | Some (k', c') => firstn j l ++ (if ((c' + c) mod m =? 0)%Z then [] else [(k', ((c' + c) mod m)%Z)]) ++ skipn (S j) l
    | None => l
    end
  else firstn j l ++ (k, c) :: skipn j l.
Lemma ins_at_slot : forall m k c l, ins m k c l = at_slot m k c l.
Proof.
  intros m k c l. unfold at_slot. induction l as [|[k' c'] l IH]; [reflexivity|].
  cbn [ins slot fst snd].
  destruct (flist_eqb k k') eqn:E.
  - apply flist_eqb_iff in E. subst k'. rewrite flt_irreflexive. cbn [negb fst snd nth_error firstn skipn app].
    destruct ((c' + c) mod m =? 0)%Z; reflexivity.
  - assert (N : k <> k') by (intros Ek; apply flist_eqb_iff in Ek; congruence).
    destruct (flt k k') eqn:F.
    + rewrite (flt_asymmetric _ _ F). reflexivity.
    + rewrite (flt_total _ _ N F). cbn [fst snd nth_error firstn skipn app]. rewrite IH.
      destruct (snd (slot k l)); [|reflexivity].
      destruct (nth_error l (fst (slot k l))) as [[k'' c'']|]; reflexivity.
Qed.

(* The model's operations keep monomials in factor order. *)
Lemma ordered_cons : forall m l, ordered (m :: l) <-> (forall m', In m' l -> flt (fst m) (fst m') = true) /\ ordered l.
Proof. reflexivity. Qed.
Lemma ins_in : forall m k c l x, In x (ins m k c l) -> fst x = k \/ In x l.
Proof.
  intros m k c l. induction l as [|[k' c'] l IH]; intros x H; cbn [ins In] in *.
  - destruct H as [<-|[]]. left. reflexivity.
  - destruct (flist_eqb k k') eqn:E.
    + apply flist_eqb_iff in E. subst k'. destruct ((c' + c) mod m =? 0)%Z; cbn [In] in H; [tauto|].
      destruct H as [<-|H]; [left; reflexivity | tauto].
    + destruct (flt k k'); cbn [In] in H; [destruct H as [<-|H]; [left; reflexivity | tauto]|].
      destruct H as [<-|H]; [tauto|]. destruct (IH x H); tauto.
Qed.
Lemma ins_ordered : forall m k c l, ordered l -> ordered (ins m k c l).
Proof.
  intros m k c l. induction l as [|[k' c'] l IH]; intros H; cbn [ins].
  - cbn. tauto.
  - destruct H as [Hh Ht]. destruct (flist_eqb k k') eqn:E.
    + apply flist_eqb_iff in E. subst k'. destruct ((c' + c) mod m =? 0)%Z; [exact Ht|]. split; [exact Hh | exact Ht].
    + assert (N : k <> k') by (intros Ek; apply flist_eqb_iff in Ek; congruence).
      destruct (flt k k') eqn:F.
      * split; [|split; [exact Hh | exact Ht]]. intros x [<-|X]; [exact F|]. apply (flt_trans _ k'); [exact F | exact (Hh x X)].
      * pose proof (flt_total _ _ N F) as G. split; [|exact (IH Ht)].
        intros x X. destruct (ins_in _ _ _ _ _ X) as [->|X']; [exact G | exact (Hh x X')].
Qed.

(* Every monomial a polynomial of the model gets has factors. *)
Definition with_factors (l : list mono) : Prop := Forall (fun m => fst m <> []) l.
Lemma ins_with_factors : forall m k c l, k <> [] -> with_factors l -> with_factors (ins m k c l).
Proof.
  intros m k c l K H. induction H as [|[k' c'] l Hk H IH]; cbn [ins]; [repeat constructor; exact K|].
  destruct (flist_eqb k k'); [destruct ((c' + c) mod m =? 0)%Z; [exact H | constructor; assumption]|].
  destruct (flt k k').
  - constructor; [exact K | constructor; assumption].
  - constructor; [exact Hk | exact IH].
Qed.
Lemma accumulate_with_factors : forall m p k c, with_factors (fst p) -> with_factors (fst (Normalize.accumulate m p k c)).
Proof.
  intros m [l z] k c H. unfold Normalize.accumulate. destruct (c mod m =? 0)%Z; [exact H|].
  destruct k as [|t k]; [exact H|]. apply ins_with_factors; [discriminate | exact H].
Qed.
Lemma accumulate_ordered : forall m p k c, ordered (fst p) -> ordered (fst (Normalize.accumulate m p k c)).
Proof.
  intros m [l z] k c H. unfold Normalize.accumulate. destruct (c mod m =? 0)%Z; [exact H|].
  destruct k as [|t k]; [exact H|]. apply ins_ordered. exact H.
Qed.
Lemma fold_accumulate : forall (P : list mono -> Prop) A (f : A -> list term) (g : A -> Z) m xs p,
  (forall q k c, P (fst q) -> P (fst (Normalize.accumulate m q k c))) -> P (fst p) ->
  P (fst (fold_left (fun acc x => Normalize.accumulate m acc (f x) (g x)) xs p)).
Proof. intros P A f g m xs. induction xs as [|x xs IH]; intros p K H; cbn [fold_left]; [exact H|]. apply IH; auto. Qed.
Lemma psum_keeps : forall (P : list mono -> Prop) m into added scale,
  (forall q k c, P (fst q) -> P (fst (Normalize.accumulate m q k c))) -> P (fst into) -> P (fst (psum m into added scale)).
Proof.
  intros P m into added scale K H. unfold psum. cbn [fst].
  apply (fold_accumulate P mono fst (fun kc => snd kc * scale)%Z); assumption.
Qed.
Lemma pprod_keeps : forall (P : list mono -> Prop) m l r,
  (forall q k c, P (fst q) -> P (fst (Normalize.accumulate m q k c))) -> P [] -> P (fst (pprod m l r)).
Proof.
  intros P m l r K H. unfold pprod.
  assert (G : forall xs (acc : poly), P (fst acc) -> P (fst (fold_left (fun acc lm =>
     fold_left (fun acc2 rm => Normalize.accumulate m acc2 (fmerge (fst lm) (fst rm)) (snd lm * snd rm)%Z) (each r) acc) xs acc))).
  { induction xs as [|x xs IH]; intros acc A; cbn [fold_left]; [exact A|]. apply IH.
    apply (fold_accumulate P mono (fun rm => fmerge (fst x) (fst rm)) (fun rm => snd x * snd rm)%Z); assumption. }
  apply G. exact H.
Qed.
Lemma read_keeps : forall (P : list mono -> Prop) w s t,
  (forall q k c, P (fst q) -> P (fst (Normalize.accumulate (tmod w) q k c))) -> P [] -> (forall t, P [([t], 1%Z)]) ->
  P (fst (Normalize.read w s t)).
Proof.
  intros P w s t K H A. induction t using term_ind'; cbn [Normalize.read]; try apply A.
  - destruct (same_int w s w0 s0); [exact H | apply A].
  - destruct ts as [|a [|b [|c ts]]]; try apply A.
    destruct (is_arith o && same_int w s w0 s0); [|apply A].
    inversion H0 as [|? ? Ha Hr]; subst. inversion Hr as [|? ? Hb _]; subst.
    destruct o; try (apply pprod_keeps; assumption); apply psum_keeps; assumption.
Qed.
Lemma read_ordered : forall w s t, ordered (fst (Normalize.read w s t)).
Proof.
  intros w s t. apply read_keeps; [apply accumulate_ordered | exact I | intros u; cbn; tauto].
Qed.
Lemma read_with_factors : forall w s t, with_factors (fst (Normalize.read w s t)).
Proof.
  intros w s t. apply read_keeps; [apply accumulate_with_factors | constructor | intros u; repeat constructor; discriminate].
Qed.

(* The slot of a key that is absent, and a row before it or after it. *)
Lemma slot_spec : forall k l j,
  (j < fst (slot k l))%nat -> forall m, nth_error l j = Some m -> flt (fst m) k = true.
Proof.
  intros k l. induction l as [|m0 l IH]; intros j J m E; cbn [slot fst] in J; [lia|].
  destruct (flt (fst m0) k) eqn:F; cbn [fst] in J; [|lia].
  destruct j as [|j]; cbn [nth_error] in E; [injection E as <-; exact F|]. apply (IH j); [lia | exact E].
Qed.
