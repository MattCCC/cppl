(* Meaning of the scalar obligations reconstructed by the VIR coverage gate.
   The C++ correspondence still needs a proof of lowering the real AST. Here
   the operands are represented, typed integer values and the guards are
   the actual core propositions used for signed arithmetic and division. *)
From Stdlib Require Import List Bool ZArith Lia.
From CppL Require Import Syntax Semantics IntFacts SpecificationComposition.
Import ListNotations.
Local Open Scope Z_scope.

Inductive scalar_arithmetic := ScalarAdd | ScalarSub | ScalarMul | ScalarQuot | ScalarRem.
Definition scalar_core_op k := match k with
  | ScalarAdd => AddWrap | ScalarSub => SubWrap | ScalarMul => MulWrap
  | ScalarQuot => OQuot | ScalarRem => ORem end.
Definition scalar_exact k (a b : Z) := match k with
  | ScalarAdd => a+b | ScalarSub => a-b | ScalarMul => a*b
  | ScalarQuot => Z.quot a b | ScalarRem => Z.rem a b end.
Definition scalar_test o w s a b := pred (Prim o w s [a;b]) true.
Definition scalar_nonzero w s b := scalar_test ONe w s b (Lit w s 0).
Definition scalar_division_range w a b := PImp
  (scalar_test OEq w true a (Lit w true (min_int w true)))
  (scalar_test ONe w true b (Lit w true (-1))).
Definition scalar_obligations k w (s : bool) a b : list prop := match k with
  | ScalarAdd => if s then [scalar_test AddFits w s a b] else []
  | ScalarSub => if s then [scalar_test SubFits w s a b] else []
  | ScalarMul => if s then [scalar_test MulFits w s a b] else []
  | ScalarQuot | ScalarRem => scalar_nonzero w s b ::
      (if s then [scalar_division_range w a b] else [])
  end.
(* Independent partial semantics. Mathematical integers in the core are
   deliberately not identified here with a C++ machine type. *)
Definition scalar_safe k w (s : bool) a b : Prop := match k with
  | ScalarAdd | ScalarSub | ScalarMul => if s then in_range w s (scalar_exact k a b) else True
  | ScalarQuot | ScalarRem => b <> 0 /\ (if s then a = min_int w true -> b <> -1 else True)
  end.
Definition scalar_safe_b k w (s : bool) a b : bool := match k with
  | ScalarAdd | ScalarSub | ScalarMul => if s then in_rangeb w s (scalar_exact k a b) else true
  | ScalarQuot | ScalarRem => negb (b =? 0) &&
      (if s then negb (a =? min_int w true) || negb (b =? -1) else true)
  end.
Definition scalar_result k w (s : bool) a b := match k with
  | ScalarAdd | ScalarSub | ScalarMul => if s then scalar_exact k a b else wrap w s (scalar_exact k a b)
  | ScalarQuot | ScalarRem => scalar_exact k a b end.
Definition scalar_run k w s a b : option Z :=
  if scalar_safe_b k w s a b then Some (scalar_result k w s a b) else None.
Lemma scalar_safe_decision : forall k w s a b,
  scalar_safe_b k w s a b = true <-> scalar_safe k w s a b.
Proof.
  intros k w [] a b; destruct k;
    cbn [scalar_safe_b scalar_safe scalar_exact]; try tauto; try apply in_rangeb_iff;
    rewrite andb_true_iff, ?orb_true_iff, !negb_true_iff, !Z.eqb_neq;
    try tauto; destruct (Z.eq_dec a (min_int w true)); tauto.
Qed.
Theorem scalar_run_exact : forall k w s a b r,
  scalar_run k w s a b = Some r <-> scalar_safe k w s a b /\ r = scalar_result k w s a b.
Proof.
  intros. unfold scalar_run. destruct (scalar_safe_b k w s a b) eqn:E.
  - apply scalar_safe_decision in E. split; [intro H; inversion H; auto|intros [_ ->]; reflexivity].
  - split; [discriminate|]. intros [S _]. apply scalar_safe_decision in S. congruence.
Qed.
Theorem scalar_run_refusal : forall k w s a b,
  scalar_run k w s a b = None <-> ~ scalar_safe k w s a b.
Proof.
  intros. unfold scalar_run. destruct (scalar_safe_b k w s a b) eqn:E.
  - apply scalar_safe_decision in E. split; [discriminate|tauto].
  - split; [intros _ S; apply scalar_safe_decision in S; congruence|reflexivity].
Qed.
Lemma scalar_unsigned_quot_range : forall w a b,
  (1 <= w)%nat -> in_range w false a -> in_range w false b -> b <> 0 ->
  in_range w false (Z.quot a b).
Proof.
  intros w a b W A B N. unfold in_range, min_int, max_int in *.
  assert (Pos : 0 < b) by lia. rewrite Z.quot_div_nonneg by lia.
  split.
  - apply Z.div_pos; lia.
  - apply Z.div_le_upper_bound; [lia|]. nia.
Qed.

Lemma scalar_forall_nil : forall A (P : A -> Prop), Forall P [] <-> True.
Proof. intros; split; intros; [exact I|constructor]. Qed.
Lemma scalar_forall_cons : forall A (P : A -> Prop) x xs,
  Forall P (x::xs) <-> P x /\ Forall P xs.
Proof. intros; split; [intros E; inversion E; auto|intros [H T]; now constructor]. Qed.

Section Meaning.
Variable Abs : Type.
Variable I : interp Abs.
Local Abbreviation ev := (eval Abs I).
Local Abbreviation hs := (holds Abs I).
Lemma scalar_add_fits_meaning : forall rho w s a b x y,
  ev rho a = VZ x -> ev rho b = VZ y ->
  hs rho (scalar_test AddFits w s a b) <-> tin_range w s (x+y).
Proof.
  intros rho w s a b x y X Y. unfold scalar_test, pred.
  cbn [strip_not holds eval map]. rewrite X,Y. cbn [prim_eval zv b2v].
  rewrite <- tin_rangeb_iff. destruct (tin_rangeb w s (x+y)); split; intro H; try reflexivity; discriminate.
Qed.
Lemma scalar_sub_fits_meaning : forall rho w s a b x y,
  ev rho a = VZ x -> ev rho b = VZ y ->
  hs rho (scalar_test SubFits w s a b) <-> tin_range w s (x-y).
Proof.
  intros rho w s a b x y X Y. unfold scalar_test, pred.
  cbn [strip_not holds eval map]. rewrite X,Y. cbn [prim_eval zv b2v].
  rewrite <- tin_rangeb_iff. destruct (tin_rangeb w s (x-y)); split; intro H; try reflexivity; discriminate.
Qed.
Lemma scalar_mul_fits_meaning : forall rho w s a b x y,
  ev rho a = VZ x -> ev rho b = VZ y ->
  hs rho (scalar_test MulFits w s a b) <-> tin_range w s (x*y).
Proof.
  intros rho w s a b x y X Y. unfold scalar_test, pred.
  cbn [strip_not holds eval map]. rewrite X,Y. cbn [prim_eval zv b2v].
  rewrite <- tin_rangeb_iff. destruct (tin_rangeb w s (x*y)); split; intro H; try reflexivity; discriminate.
Qed.
Lemma scalar_equal_meaning : forall rho w s a b x y,
  ev rho a = VZ x -> ev rho b = VZ y ->
  hs rho (scalar_test OEq w s a b) <-> x = y.
Proof.
  intros rho w s a b x y X Y. unfold scalar_test,pred. cbn [strip_not holds].
  rewrite X,Y. split; congruence.
Qed.
Lemma scalar_unequal_meaning : forall rho w s a b x y,
  ev rho a = VZ x -> ev rho b = VZ y ->
  hs rho (scalar_test ONe w s a b) <-> x <> y.
Proof.
  intros rho w s a b x y X Y. unfold scalar_test,pred.
  cbn [strip_not negb holds eval map]. rewrite X,Y. cbn [prim_eval zv b2v].
  rewrite <- Z.eqb_neq. destruct (x =? y); split; intro H; try reflexivity; discriminate.
Qed.
Lemma scalar_nonzero_meaning : forall rho w s b y,
  ev rho b = VZ y -> hs rho (scalar_nonzero w s b) <-> y <> 0.
Proof. intros. unfold scalar_nonzero. eapply scalar_unequal_meaning; [exact H|reflexivity]. Qed.
Lemma scalar_division_range_meaning : forall rho w a b x y,
  ev rho a = VZ x -> ev rho b = VZ y ->
  hs rho (scalar_division_range w a b) <-> (x = min_int w true -> y <> -1).
Proof.
  intros. unfold scalar_division_range. cbn [holds].
  rewrite (scalar_equal_meaning rho w true a (Lit w true (min_int w true)) x (min_int w true) H eq_refl).
  rewrite (scalar_unequal_meaning rho w true b (Lit w true (-1)) y (-1) H0 eq_refl). reflexivity.
Qed.
Theorem scalar_obligations_meaning : forall k rho w s a b x y,
  (1 <= w)%nat -> ev rho a = VZ x -> ev rho b = VZ y ->
  Forall (hs rho) (scalar_obligations k w s a b) <-> scalar_safe k w s x y.
Proof.
  intros k rho w s a b x y W X Y. destruct k, s;
    cbn [scalar_obligations scalar_safe scalar_exact]; repeat rewrite scalar_forall_cons;
    repeat rewrite scalar_forall_nil;
    try rewrite (scalar_add_fits_meaning rho w true a b x y X Y);
    try rewrite (scalar_sub_fits_meaning rho w true a b x y X Y);
    try rewrite (scalar_mul_fits_meaning rho w true a b x y X Y);
    try rewrite (scalar_nonzero_meaning rho w true b y Y);
    try rewrite (scalar_nonzero_meaning rho w false b y Y);
    try rewrite (scalar_division_range_meaning rho w a b x y X Y);
    try rewrite tin_range_machine by exact W; tauto.
Qed.
Theorem scalar_lowered_value_exact : forall k rho w s a b x y r,
  (1 <= w)%nat -> in_range w s x -> in_range w s y ->
  ev rho a = VZ x -> ev rho b = VZ y -> scalar_run k w s x y = Some r ->
  ev rho (Prim (scalar_core_op k) w s [a;b]) = VZ r.
Proof.
  intros k rho w s a b x y r W Xrange Yrange X Y Run.
  apply scalar_run_exact in Run as [Safe ->].
  destruct k, s; cbn [scalar_core_op scalar_result scalar_exact scalar_safe eval map] in *;
    rewrite X,Y; cbn [prim_eval zv];
    try (rewrite twrap_machine by exact W; reflexivity);
    try (rewrite twrap_small; [reflexivity|apply tin_range_machine; assumption]).
  all: destruct Safe as [NZ Range]; assert (B : (y =? 0) = false) by (now apply Z.eqb_neq); rewrite B.
  - f_equal. apply quot_value; try assumption. destruct (Z.eq_dec x (min_int w true)); auto.
  - f_equal. apply twrap_small. apply tin_range_machine; [exact W|]. eapply scalar_unsigned_quot_range; eauto.
  - reflexivity.
  - reflexivity.
Qed.
Theorem scalar_lowered_defined_execution : forall k rho w s a b x y,
  (1 <= w)%nat -> in_range w s x -> in_range w s y -> ev rho a = VZ x -> ev rho b = VZ y ->
  Forall (hs rho) (scalar_obligations k w s a b) ->
  exists r, scalar_run k w s x y = Some r /\ ev rho (Prim (scalar_core_op k) w s [a;b]) = VZ r.
Proof.
  intros k rho w s a b x y W RX RY X Y Guards.
  pose proof (proj1 (scalar_obligations_meaning k rho w s a b x y W X Y) Guards) as Safe.
  exists (scalar_result k w s x y). assert (Run : scalar_run k w s x y = Some (scalar_result k w s x y)).
  { apply scalar_run_exact. auto. }
  split; [exact Run|exact (scalar_lowered_value_exact k rho w s a b x y _ W RX RY X Y Run)].
Qed.
End Meaning.

(* Boundary examples exercise refusal before any totalized core value may
   be used as if it were the result of a defined C++ machine operation. *)
Example signed_add_boundary_refused : scalar_run ScalarAdd 8 true 127 1 = None.
Proof. reflexivity. Qed.
Example unsigned_add_wraps : scalar_run ScalarAdd 8 false 255 1 = Some 0.
Proof. reflexivity. Qed.
Example signed_quot_min_refused : scalar_run ScalarQuot 8 true (-128) (-1) = None.
Proof. reflexivity. Qed.
Example signed_rem_min_refused : scalar_run ScalarRem 8 true (-128) (-1) = None.
Proof. reflexivity. Qed.
Example signed_rem_truncates : scalar_run ScalarRem 8 true (-7) 3 = Some (-1).
Proof. reflexivity. Qed.
