(* A forward, bounded-integer model of the certificate checking loop in
   kernel/src/linear.cpp. It proves mathematical soundness of this bounded
   algorithm, independently of the unbounded right fold in Certificate.v.
   Source execution, std::map representation, and builder correspondence are
   not established here. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Certificate.
From CppL Require ReplayLimits.
Import ListNotations.
Open Scope Z_scope.

Definition wide_limit : Z := 2 ^ 127.
Definition fits_wide := ReplayLimits.wide.
Definition checked_wide (x : Z) : option Z := if fits_wide x then Some x else None.
Definition checked_madd (acc a k : Z) : option Z :=
  match checked_wide (a * k) with
  | Some scaled => checked_wide (acc + scaled)
  | None => None
  end.

Lemma checked_wide_exact : forall x r,
  checked_wide x = Some r -> r = x /\ -wide_limit <= r < wide_limit.
Proof.
  intros x r E. unfold checked_wide in E.
  destruct (fits_wide x) eqn:B; [|discriminate].
  inversion E; subst. split; [reflexivity|].
  unfold fits_wide, ReplayLimits.wide in B.
  fold wide_limit in B. apply andb_true_iff in B as [L H].
  apply Z.leb_le in L. apply Z.ltb_lt in H. lia.
Qed.

Lemma checked_madd_exact : forall acc a k r,
  checked_madd acc a k = Some r -> r = acc + a * k.
Proof.
  intros acc a k r E. unfold checked_madd in E.
  destruct (checked_wide (a*k)) as [scaled|] eqn:H; [|discriminate].
  apply checked_wide_exact in H as [-> _].
  apply checked_wide_exact in E as [-> _]. reflexivity.
Qed.

Definition coeffs := list (nat * Z).
Fixpoint coeff_at (v : nat) (xs : coeffs) : Z :=
  match xs with [] => 0 | (u,b)::rest => if Nat.eqb u v then b else coeff_at v rest end.

(* Iterate in C++ order. A successful update means both multiplication and
   addition fit Wide. add_coeff represents a mathematical map update, whose
   implementation as a native std::map remains a refinement obligation. *)
Fixpoint checked_terms (k : Z) (ts acc : coeffs) : option coeffs :=
  match ts with
  | [] => Some acc
  | (v,a)::rest =>
      match checked_madd (coeff_at v acc) a k with
      | Some _ => checked_terms k rest (add_coeff v (k*a) acc)
      | None => None
      end
  end.

Lemma checked_terms_value : forall k ts acc result sg,
  checked_terms k ts acc = Some result ->
  linear sg result = linear sg acc + k * linear sg ts.
Proof.
  intros k ts; induction ts as [|[v a] ts IH]; intros acc result sg E.
  - simpl in E. inversion E; subst. simpl. ring.
  - cbn [checked_terms] in E.
    destruct (checked_madd (coeff_at v acc) a k) eqn:K; [|discriminate].
    rewrite (IH _ _ sg E), linear_add_coeff. unfold linear. cbn [fold_right fst snd]. ring.
Qed.

Fixpoint checked_combination (active : list constraint) (ms : list (nat * Z))
    (acc : coeffs) (c : Z) : option (coeffs * Z) :=
  match ms with
  | [] => Some (acc,c)
  | (position,k)::rest =>
      if 0 <? k then
        match nth_error active position with
        | Some row =>
            match checked_terms k (terms row) acc with
            | Some acc' =>
                match checked_madd c (constant row) k with
                | Some c' => checked_combination active rest acc' c'
                | None => None
                end
            | None => None
            end
        | None => None
        end
      else None
  end.

(* Invariant for the actual left-to-right accumulation strategy: if the
   standing constraints hold, its total value can never increase. *)
Lemma combination_nonincreasing : forall active ms acc c out k sg,
  Forall (sat sg) active ->
  checked_combination active ms acc c = Some (out,k) ->
  linear sg out + k <= linear sg acc + c.
Proof.
  intros active ms; induction ms as [|[p m] ms IH]; intros acc c out k sg S E.
  - simpl in E. inversion E; subst. lia.
  - cbn [checked_combination] in E. destruct (0 <? m) eqn:P; [|discriminate].
    destruct (nth_error active p) as [row|] eqn:N; [|discriminate].
    destruct (checked_terms m (terms row) acc) as [acc'|] eqn:T; [|discriminate].
    destruct (checked_madd c (constant row) m) as [c'|] eqn:C; [|discriminate].
    specialize (IH _ _ _ _ _ S E).
    pose proof (checked_terms_value _ _ _ _ sg T) as V.
    apply checked_madd_exact in C. apply Z.ltb_lt in P.
    apply nth_error_In in N. rewrite Forall_forall in S. specialize (S row N).
    unfold sat, value in S. nia.
Qed.

Definition native_farkas (active : list constraint) (ms : list (nat * Z)) : bool :=
  match ms with
  | [] => false
  | _ => increasing (map fst ms) &&
      match checked_combination active ms [] 0 with
      | Some (cs,k) => all_zero cs && (0 <? k)
      | None => false
      end
  end.

Theorem native_farkas_sound : forall active ms sg,
  native_farkas active ms = true -> Forall (sat sg) active -> False.
Proof.
  intros active [|m ms] sg E S; [discriminate|].
  unfold native_farkas in E. apply andb_true_iff in E as [_ E].
  destruct (checked_combination active (m::ms) [] 0) as [[cs k]|] eqn:C; [|discriminate].
  apply andb_true_iff in E as [Z P]. apply Z.ltb_lt in P.
  pose proof (combination_nonincreasing active (m::ms) [] 0 cs k sg S C) as V.
  rewrite (linear_all_zero sg cs Z) in V. cbn [linear fold_right] in V. lia.
Qed.

(* Both split children and both disjunction children must succeed. The
   native split encodes int64_t coefficients and a constant, so its negation
   and the +1 margin fit the 128-bit representation. The recursive node/depth
   budgets may only refuse; they are not modeled in this unbudgeted relation. *)
Definition fits_i64 (z : Z) := (-(2^63) <=? z) && (z <? 2^63).

Fixpoint native_refutes (s : system) (active : list constraint) (c : certificate) : bool :=
  match c with
  | FarkasSum ms => native_farkas active ms
  | IntegerSplit ts k below above =>
      let form := {| terms := ts; constant := k |} in
      increasing_vars ts (nvars s) && fits_i64 k && forallb (fun vc => fits_i64 (snd vc)) ts &&
      native_refutes s (active ++ [form]) below &&
      native_refutes s (active ++ [negate_plus_one form]) above
  | DisjunctionCases d first second =>
      match nth_error (disjunctions s) d with
      | Some (m0,m1) => native_refutes s (active ++ [m0]) first &&
                        native_refutes s (active ++ [m1]) second
      | None => false
      end
  end.

Theorem native_refutes_sound : forall s c active sg,
  native_refutes s active c = true -> Forall (sat sg) active ->
  (forall m0 m1, In (m0,m1) (disjunctions s) -> sat sg m0 \/ sat sg m1) -> False.
Proof.
  intros s c. induction c as [ms|ts k below IHb above IHa|d first IHf second IHs];
    intros active sg E S D; cbn [native_refutes] in E.
  - eapply native_farkas_sound; eauto.
  - apply andb_true_iff in E as [E Ea]. apply andb_true_iff in E as [_ Eb].
    destruct (split_cover sg ts k) as [H|H].
    + eapply IHb; [exact Eb| |exact D]. apply Forall_app. split; [exact S|]. constructor; auto.
    + eapply IHa; [exact Ea| |exact D]. apply Forall_app. split; [exact S|]. constructor; auto.
  - destruct (nth_error (disjunctions s) d) as [[a b]|] eqn:N; [|discriminate].
    apply andb_true_iff in E as [Ef Es]. apply nth_error_In in N.
    destruct (D a b N) as [H|H].
    + eapply IHf; [exact Ef| |exact D]. apply Forall_app. split; [exact S|]. constructor; auto.
    + eapply IHs; [exact Es| |exact D]. apply Forall_app. split; [exact S|]. constructor; auto.
Qed.

Corollary native_certificate_sound : forall s c sg,
  native_refutes s (constraints s) c = true ->
  Forall (sat sg) (constraints s) ->
  (forall m0 m1, In (m0,m1) (disjunctions s) -> sat sg m0 \/ sat sg m1) -> False.
Proof. intros. eapply native_refutes_sound; eauto. Qed.

Example overflowing_product_refused : checked_madd 0 (2^126) 2 = None.
Proof. vm_compute. reflexivity. Qed.
Example overflowing_sum_refused : checked_madd (2^127-1) 1 1 = None.
Proof. vm_compute. reflexivity. Qed.
Example minimum_wide_allowed : checked_wide (-(2^127)) = Some (-(2^127)).
Proof. vm_compute. reflexivity. Qed.
Example positive_constant_certificate :
  native_farkas [{| terms := []; constant := 1 |}] [(0%nat,1)] = true.
Proof. vm_compute. reflexivity. Qed.

Definition native_check_certificate (s : system) (c : certificate) : bool :=
  native_refutes s (constraints s) c.

Corollary native_check_certificate_sound : forall s c,
  native_check_certificate s c = true -> forall sg,
  Forall (sat sg) (constraints s) ->
  (forall m0 m1, In (m0,m1) (disjunctions s) -> sat sg m0 \/ sat sg m1) -> False.
Proof. intros s c E sg. eapply native_certificate_sound; eauto. Qed.

(* Refinement, not just soundness: a successful bounded forward accumulation
   yields an accepted certificate in the existing exact checker. The order of
   coefficient entries is immaterial, but their values are not. This closes
   the mathematical forward-loop / right-fold boundary for all certificates.
   The native source execution still has to be related to this forward loop. *)
Definition default_constraint := {| terms := []; constant := 0 |}.
Definition reference_coefficients (active : list constraint) (ms : list (nat * Z)) : coeffs :=
  fold_right (fun pm acc =>
    add_scaled (snd pm) (terms (nth (fst pm) active default_constraint)) acc) [] ms.
Definition reference_constant (active : list constraint) (ms : list (nat * Z)) : Z :=
  fold_right (fun pm acc => snd pm * constant (nth (fst pm) active default_constraint) + acc) 0 ms.

Lemma lookup_nth_default : forall (A : Type) (xs : list A) i x d,
  nth_error xs i = Some x -> nth i xs d = x.
Proof.
  intros A xs. induction xs as [|a xs IH]; intros [|i] x d E; simpl in *; try discriminate.
  - now inversion E.
  - eapply IH; eauto.
Qed.

Lemma checked_combination_admissible : forall active ms acc c out k,
  checked_combination active ms acc c = Some (out,k) ->
  forallb (fun pm => Nat.ltb (fst pm) (length active) && Z.ltb 0 (snd pm)) ms = true.
Proof.
  intros active ms; induction ms as [|[p m] ms IH]; intros acc c out k E; cbn [checked_combination] in E.
  - reflexivity.
  - destruct (0 <? m) eqn:P; [|discriminate E].
    destruct (nth_error active p) as [row|] eqn:N; [|discriminate E].
    destruct (checked_terms m (terms row) acc) as [acc'|] eqn:T; [|discriminate E].
    destruct (checked_madd c (constant row) m) as [c'|] eqn:C; [|discriminate E].
    assert (L : Nat.ltb p (length active) = true).
    { apply Nat.ltb_lt. apply nth_error_Some. rewrite N. discriminate. }
    cbn [forallb fst snd]. rewrite L, P, (IH _ _ _ _ E). reflexivity.
Qed.

Lemma checked_combination_exact : forall active ms acc c out k,
  checked_combination active ms acc c = Some (out,k) ->
  forall sg, linear sg out = linear sg acc + linear sg (reference_coefficients active ms) /\
    k = c + reference_constant active ms.
Proof.
  intros active ms; induction ms as [|[p m] ms IH]; intros acc c out k E sg; cbn [checked_combination] in E.
  - inversion E; subst. cbn [reference_coefficients reference_constant fold_right linear]. split; ring.
  - destruct (0 <? m) eqn:P; [|discriminate E].
    destruct (nth_error active p) as [row|] eqn:N; [|discriminate E].
    destruct (checked_terms m (terms row) acc) as [acc'|] eqn:T; [|discriminate E].
    destruct (checked_madd c (constant row) m) as [c'|] eqn:C; [|discriminate E].
    destruct (IH _ _ _ _ E sg) as [V K].
    pose proof (checked_terms_value _ _ _ _ sg T) as Tv.
    apply checked_madd_exact in C.
    pose proof (lookup_nth_default _ _ _ _ default_constraint N) as N'.
    change (linear sg out = linear sg acc + linear sg
      (add_scaled m (terms (nth p active default_constraint)) (reference_coefficients active ms)) /\
      k = c + (m * constant (nth p active default_constraint) + reference_constant active ms)).
    rewrite N', linear_add_scaled, V, Tv, K, C. split; ring.
Qed.

Lemma add_coeff_support : forall xs v a u,
  In u (map fst (add_coeff v a xs)) -> u = v \/ In u (map fst xs).
Proof.
  induction xs as [|[w b] xs IH]; intros v a u H; cbn [add_coeff] in H.
  - cbn [map fst] in H. simpl in H. intuition congruence.
  - destruct (Nat.eqb w v) eqn:E; cbn [map fst] in H |- *.
    + right. exact H.
    + destruct H as [H|H]; [right; now left|].
      destruct (IH v a u H) as [Eq|InTail]; [now left|right; now right].
Qed.

Lemma add_coeff_unique : forall xs v a,
  NoDup (map fst xs) -> NoDup (map fst (add_coeff v a xs)).
Proof.
  induction xs as [|[w b] xs IH]; intros v a U; cbn [add_coeff map fst] in *.
  - constructor; [simpl; tauto|constructor].
  - destruct (Nat.eqb w v) eqn:E; cbn [map fst].
    + exact U.
    + inversion U as [|? ? Fresh Rest]; subst. constructor.
      * intro H. destruct (add_coeff_support _ _ _ _ H) as [Eq|InTail]; [|contradiction].
        apply Nat.eqb_neq in E. contradiction.
      * now apply IH.
Qed.

Lemma add_scaled_unique : forall ts k acc,
  NoDup (map fst acc) -> NoDup (map fst (add_scaled k ts acc)).
Proof.
  induction ts as [|[v a] ts IH]; intros k acc U.
  - exact U.
  - change (NoDup (map fst (add_coeff v (k*a) (add_scaled k ts acc)))).
    apply add_coeff_unique. now apply IH.
Qed.

Lemma reference_coefficients_unique : forall active ms,
  NoDup (map fst (reference_coefficients active ms)).
Proof.
  intros active ms. induction ms as [|[p m] ms IH].
  - constructor.
  - change (NoDup (map fst (add_scaled m (terms (nth p active default_constraint))
      (reference_coefficients active ms)))). now apply add_scaled_unique.
Qed.

Definition basis (v u : nat) : Z := if Nat.eqb u v then 1 else 0.
Lemma missing_basis_zero : forall xs v,
  ~ In v (map fst xs) -> linear (basis v) xs = 0.
Proof.
  induction xs as [|[w a] xs IH]; intros v H; cbn [linear fold_right fst snd].
  - reflexivity.
  - cbn [map fst] in H.
    assert (N : Nat.eqb w v = false) by (apply Nat.eqb_neq; intro E; apply H; now left).
    assert (R : ~ In v (map fst xs)) by (intro E; apply H; now right).
    change (a * basis v w + linear (basis v) xs = 0).
    unfold basis at 1. rewrite N, (IH v R). ring.
Qed.

(* A unique finite coefficient map is zero exactly when its linear functional
   vanishes at every integer valuation. The unit-basis probes below are a
   mathematical argument, not a finite test of the native code. *)
Lemma zero_linear_unique : forall xs,
  NoDup (map fst xs) -> (forall sg, linear sg xs = 0) -> all_zero xs = true.
Proof.
  induction xs as [|[v a] xs IH]; intros U E; [reflexivity|].
  cbn [map fst] in U. inversion U as [|? ? Fresh Rest]; subst.
  assert (A : a = 0).
  { specialize (E (basis v)). change (a * basis v v + linear (basis v) xs = 0) in E.
    unfold basis at 1 in E. rewrite Nat.eqb_refl, (missing_basis_zero xs v Fresh) in E. lia. }
  subst a. cbn [all_zero forallb snd Z.eqb andb]. apply IH; [exact Rest|].
  intro sg. specialize (E sg). change (0 * sg v + linear sg xs = 0) in E. lia.
Qed.

Theorem native_farkas_refines : forall active ms,
  native_farkas active ms = true -> farkas active ms = true.
Proof.
  intros active [|m ms] E; [discriminate E|].
  unfold native_farkas in E. apply andb_true_iff in E as [Order E].
  destruct (checked_combination active (m::ms) [] 0) as [[cs k]|] eqn:C; [|discriminate E].
  apply andb_true_iff in E as [Zero Positive].
  pose proof (checked_combination_admissible _ _ _ _ _ _ C) as Valid.
  assert (AllZero : all_zero (reference_coefficients active (m::ms)) = true).
  { apply zero_linear_unique; [apply reference_coefficients_unique|]. intro sg.
    destruct (checked_combination_exact _ _ _ _ _ _ C sg) as [V _].
    rewrite (linear_all_zero sg cs Zero) in V. cbn [linear fold_right] in V. lia. }
  assert (Const : reference_constant active (m::ms) = k).
  { destruct (checked_combination_exact _ _ _ _ _ _ C (fun _ => 0)) as [_ K]. lia. }
  change (increasing (map fst (m::ms)) &&
    forallb (fun pm => Nat.ltb (fst pm) (length active) && Z.ltb 0 (snd pm)) (m::ms) &&
    (all_zero (reference_coefficients active (m::ms)) &&
      Z.ltb 0 (reference_constant active (m::ms))) = true).
  now rewrite Order, Valid, AllZero, Const, Positive.
Qed.

Theorem native_refutes_refines : forall s c active,
  native_refutes s active c = true -> refutes s active c = true.
Proof.
  intros s c. induction c as [ms|ts k below IHb above IHa|d first IHf second IHs];
    intros active E; cbn [native_refutes] in E; cbn [refutes].
  - now apply native_farkas_refines.
  - repeat rewrite andb_true_iff in E. destruct E as [[[[Order _] _] B] A].
    repeat rewrite andb_true_iff. repeat split; eauto.
  - destruct (nth_error (disjunctions s) d) as [[a b]|] eqn:N; [|discriminate E].
    apply andb_true_iff in E as [F S]. apply andb_true_iff. split; eauto.
Qed.

Corollary native_check_certificate_refines : forall s c,
  native_check_certificate s c = true -> check_certificate s c = true.
Proof. intros s c E. unfold native_check_certificate in E. unfold check_certificate. now apply native_refutes_refines. Qed.
