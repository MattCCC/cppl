(* Certificate transport across coefficient-map/list representation changes.
   The positional correspondence of variables, rows and disjunctions is
   explicit. No claim is made that the entire production Builder establishes
   this correspondence: that remains a source refinement obligation. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Certificate NativeArithmeticCertificate NativeBuilderArithmetic.
Import ListNotations.
Local Open Scope Z_scope.

Lemma linear_zero_valuation : forall xs, linear (fun _ => 0) xs = 0.
Proof.
  induction xs as [|[v a] xs IH]; [reflexivity|].
  change (a*0+linear (fun _ => 0) xs = 0). rewrite IH. ring.
Qed.
Lemma equivalent_constant : forall a b, constraint_equiv a b -> constant a = constant b.
Proof.
  intros a b E. specialize (E (fun _ => 0)). unfold Certificate.value in E.
  rewrite !linear_zero_valuation in E. lia.
Qed.
Lemma equivalent_terms : forall a b, constraint_equiv a b -> forall sg,
  linear sg (terms a) = linear sg (terms b).
Proof.
  intros a b E sg. pose proof (equivalent_constant _ _ E) as C.
  specialize (E sg). unfold Certificate.value in E. lia.
Qed.
Lemma equivalent_refl : forall a, constraint_equiv a a.
Proof. intros a sg. reflexivity. Qed.
Lemma equivalent_sym : forall a b, constraint_equiv a b -> constraint_equiv b a.
Proof. intros a b E sg. symmetry. apply E. Qed.
Lemma equivalent_negated : forall a b,
  constraint_equiv a b -> constraint_equiv (negate_plus_one a) (negate_plus_one b).
Proof.
  intros a b E sg. pose proof (equivalent_constant _ _ E) as C.
  pose proof (equivalent_terms _ _ E sg) as T.
  assert (N : forall xs, linear sg (map (fun vc : nat * Z => (fst vc,-snd vc)) xs) = - linear sg xs).
  { induction xs as [|[v z] xs IH]; [reflexivity|].
    change ((-z)*sg v+linear sg (map (fun vc : nat * Z => (fst vc,-snd vc)) xs) =
      -(z*sg v+linear sg xs)). rewrite IH. ring. }
  unfold Certificate.value, negate_plus_one. cbn [terms constant]. rewrite !N, T, C. reflexivity.
Qed.
Lemma rows_same_length : forall A B (R : A -> B -> Prop) xs ys,
  Forall2 R xs ys -> length xs = length ys.
Proof. intros A B R xs ys H. induction H; simpl; congruence. Qed.
Lemma rows_nth : forall xs ys,
  Forall2 constraint_equiv xs ys -> forall i,
  constraint_equiv (nth i xs default_constraint) (nth i ys default_constraint).
Proof.
  intros xs ys R. induction R; intros [|i]; simpl; auto using equivalent_refl.
Qed.
Lemma rows_snoc : forall xs ys a b, Forall2 constraint_equiv xs ys -> constraint_equiv a b ->
  Forall2 constraint_equiv (xs++[a]) (ys++[b]).
Proof.
  intros xs ys a b R E. induction R; simpl.
  - constructor; [exact E|constructor].
  - constructor; assumption.
Qed.
Lemma relation_nth_error : forall A B (R : A -> B -> Prop) xs ys,
  Forall2 R xs ys -> forall i a, nth_error xs i = Some a ->
  exists b, nth_error ys i = Some b /\ R a b.
Proof.
  intros A B R xs ys H. induction H; intros [|i] a E; simpl in E; try discriminate.
  - inversion E; subst. exists y. simpl. auto.
  - destruct (IHForall2 i a E) as [b [N Q]]. exists b. simpl. auto.
Qed.

Lemma reference_coefficients_transport : forall xs ys ms,
  Forall2 constraint_equiv xs ys -> forall sg,
  linear sg (reference_coefficients xs ms) = linear sg (reference_coefficients ys ms).
Proof.
  intros xs ys ms R sg. induction ms as [|[i k] ms IH]; [reflexivity|].
  change (linear sg (add_scaled k (terms (nth i xs default_constraint)) (reference_coefficients xs ms)) =
    linear sg (add_scaled k (terms (nth i ys default_constraint)) (reference_coefficients ys ms))).
  rewrite !linear_add_scaled, IH, (equivalent_terms _ _ (rows_nth _ _ R i) sg). reflexivity.
Qed.
Lemma reference_constant_transport : forall xs ys ms,
  Forall2 constraint_equiv xs ys -> reference_constant xs ms = reference_constant ys ms.
Proof.
  intros xs ys ms R. induction ms as [|[i k] ms IH]; [reflexivity|].
  change (k * constant (nth i xs default_constraint) + reference_constant xs ms =
          k * constant (nth i ys default_constraint) + reference_constant ys ms).
  rewrite IH, (equivalent_constant _ _ (rows_nth _ _ R i)). reflexivity.
Qed.
Theorem farkas_transport : forall xs ys ms,
  Forall2 constraint_equiv xs ys -> farkas xs ms = true -> farkas ys ms = true.
Proof.
  intros xs ys [|p ms] R E; [discriminate|].
  change (increasing (map fst (p::ms)) &&
    forallb (fun pm => Nat.ltb (fst pm) (length xs) && Z.ltb 0 (snd pm)) (p::ms) &&
    (all_zero (reference_coefficients xs (p::ms)) &&
      Z.ltb 0 (reference_constant xs (p::ms))) = true) in E.
  repeat rewrite andb_true_iff in E. destruct E as [[Order Valid] [Zero Positive]].
  assert (Zy : all_zero (reference_coefficients ys (p::ms)) = true).
  { apply zero_linear_unique; [apply reference_coefficients_unique|]. intro sg.
    rewrite <- (reference_coefficients_transport _ _ _ R sg).
    now apply linear_all_zero. }
  change (increasing (map fst (p::ms)) &&
    forallb (fun pm => Nat.ltb (fst pm) (length ys) && Z.ltb 0 (snd pm)) (p::ms) &&
    (all_zero (reference_coefficients ys (p::ms)) &&
      Z.ltb 0 (reference_constant ys (p::ms))) = true).
  rewrite <- (rows_same_length _ _ _ _ _ R).
  rewrite <- (reference_constant_transport _ _ (p::ms) R).
  now rewrite Order, Valid, Zy, Positive.
Qed.
Definition equivalent_disjunction (a b : constraint * constraint) : Prop :=
  constraint_equiv (fst a) (fst b) /\ constraint_equiv (snd a) (snd b).
Definition system_equiv (a b : system) : Prop :=
  nvars a = nvars b /\ Forall2 constraint_equiv (constraints a) (constraints b) /\
  Forall2 equivalent_disjunction (disjunctions a) (disjunctions b).
Theorem refutes_transport : forall s t cert xs ys,
  nvars s = nvars t -> Forall2 equivalent_disjunction (disjunctions s) (disjunctions t) ->
  Forall2 constraint_equiv xs ys -> refutes s xs cert = true -> refutes t ys cert = true.
Proof.
  intros s t cert. induction cert as [ms|ts k below IHb above IHa|d first IHf second IHs];
    intros xs ys N D R E; cbn [refutes] in E |- *.
  - eapply farkas_transport; eauto.
  - repeat rewrite andb_true_iff in E |- *. destruct E as [[O B] A].
    split; [split|].
    + rewrite <- N. exact O.
    + eapply IHb; [exact N|exact D|apply rows_snoc; [exact R|apply equivalent_refl]|exact B].
    + eapply IHa; [exact N|exact D|apply rows_snoc; [exact R|apply equivalent_refl]|exact A].
  - destruct (nth_error (disjunctions s) d) as [[a b]|] eqn:K; [|discriminate].
    destruct (relation_nth_error _ _ _ _ _ D d (a,b) K) as [[a' b'] [K' [Ra Rb]]].
    rewrite K'. apply andb_true_iff in E as [F S]. apply andb_true_iff. split.
    + eapply IHf; [exact N|exact D|apply rows_snoc; eauto|exact F].
    + eapply IHs; [exact N|exact D|apply rows_snoc; eauto|exact S].
Qed.
Theorem certificate_transport : forall s t cert,
  system_equiv s t -> check_certificate s cert = true -> check_certificate t cert = true.
Proof. intros s t cert [N [R D]] E. unfold check_certificate in *. eapply refutes_transport; eauto. Qed.
Corollary bounded_certificate_transport : forall s t cert,
  system_equiv s t -> native_check_certificate s cert = true -> check_certificate t cert = true.
Proof. intros s t cert R E. eapply certificate_transport; [exact R|now apply native_check_certificate_refines]. Qed.

(* A concrete transport that is not equality of coefficient lists: repeated
   keys and explicit zero coefficients disappear from the native map. *)
Definition map_system := {| nvars := 1; constraints :=
  [{| terms := [(0%nat,2)]; constant := 0 |}; {| terms := [(0%nat,-2)]; constant := 1 |}];
  disjunctions := [] |}.
Definition list_system := {| nvars := 1; constraints :=
  [{| terms := [(0%nat,1);(0%nat,1);(0%nat,0)]; constant := 0 |};
   {| terms := [(0%nat,-1);(0%nat,-1)]; constant := 1 |}]; disjunctions := [] |}.
Example representation_transport_example : system_equiv map_system list_system.
Proof.
  split; [reflexivity|]. split; [|constructor].
  constructor; [|constructor; [|constructor]]; intro sg;
    unfold Certificate.value, linear; cbn [terms constant fold_right fst snd]; ring.
Qed.
Example transported_certificate_example :
  check_certificate list_system (FarkasSum [(0%nat,1);(1%nat,1)]) = true.
Proof. eapply bounded_certificate_transport; [apply representation_transport_example|vm_compute; reflexivity]. Qed.

(* Integrate transport at the arithmetic leaf of the 19-rule evaluator.
   The premise below is precisely the remaining builder correspondence, not
   a theorem about the production C++ translator. The final M7 proof must
   discharge it for actual executions, including variable/row allocation. *)
From CppL Require Import Syntax Checker Linear Normalize KernelFuel NativeControlExecution.
Definition builder_procedure := list ty -> list prop -> prop -> option system.
Definition transported_arithmetic (build : builder_procedure) G Fs P k : bool :=
  match build G Fs P with Some s => native_check_certificate s k | None => false end.
Definition builder_correspondence_at (C : context) normal_fuel fuel (build : builder_procedure) : Prop :=
  forall G Fs P s, build G Fs P = Some s ->
  exists t, arithmetic_system_at (c_sig C) (c_body C) G normal_fuel fuel Fs P = Some t /\ system_equiv s t.
Definition builder_correspondence C fuel := builder_correspondence_at C max_depth fuel.
Theorem transported_arithmetic_refines_at : forall C n l build G Fs P k,
  builder_correspondence_at C n l build -> transported_arithmetic build G Fs P k = true ->
  lin_ok_at_normal n l check_certificate (c_sig C) (c_body C) G Fs P k = true.
Proof.
  intros C n l build G Fs P k R E. unfold transported_arithmetic in E.
  destruct (build G Fs P) as [s|] eqn:B; [|discriminate].
  destruct (R _ _ _ _ B) as [t [T Q]]. unfold lin_ok_at_normal. rewrite T.
  eapply bounded_certificate_transport; eauto.
Qed.
Theorem transported_arithmetic_refines : forall C l build G Fs P k,
  builder_correspondence C l build -> transported_arithmetic build G Fs P k = true ->
  lin_ok_at l check_certificate (c_sig C) (c_body C) G Fs P k = true.
Proof.
  intros C l build G Fs P k R E.
  exact (@transported_arithmetic_refines_at C max_depth l build G Fs P k R E).
Qed.
Theorem transported_control_refines : forall C n l m facts fuel build P e,
  builder_correspondence C l build ->
  execute_public (c_sig C) (fun t => Some (norm (c_sig C) (c_body C) n t))
    (transported_arithmetic build) m facts fuel P e = true ->
  kernel_check_at C n l check_certificate P e = true.
Proof.
  intros C n l m facts fuel build P e R E. unfold kernel_check_at.
  eapply execute_public_refines_with_normal; [| |exact E]. { intros t r H. now inversion H. }
  intros G Fs Q k A. eapply transported_arithmetic_refines; [exact R|exact A].
Qed.
