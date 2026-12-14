(* @N has the same erased representation as @Z but not the same domain.
   Universal binders introduce a premise, existential binders introduce a
   conjunct. Subtraction owes nonnegativity in addition to the obligations
   of mathematical integer arithmetic. These results reason about the
   lowered propositions, not the C++ elaborator as an implementation. *)
From Stdlib Require Import List Bool ZArith Lia.
From CppL Require Import Syntax Semantics ScalarOperationSemantics MathematicalScalarSemantics.
Import ListNotations.
Local Open Scope Z_scope.

Definition natural_member (t : term) := scalar_test OLe 0 true (Lit 0 true 0) t.
Definition natural_subtraction (a b : term) := scalar_test OLe 0 true b a.
Definition natural_own_obligations k a b : list prop :=
  match k with
  | ScalarSub => [natural_subtraction a b]
  | _ => math_scalar_obligations k b
  end.
Definition natural_safe k a b : Prop :=
  0 <= a /\ 0 <= b /\ math_scalar_defined k b /\
  match k with ScalarSub => b <= a | _ => True end.
Definition natural_safe_b k a b :=
  (0 <=? a) && (0 <=? b) &&
  match k with
  | ScalarSub => b <=? a
  | ScalarQuot | ScalarRem => negb (b =? 0)
  | _ => true end.
Definition natural_run k a b : option Z :=
  if natural_safe_b k a b then math_scalar_run k a b else None.
Theorem natural_safe_decision : forall k a b,
  natural_safe_b k a b = true <-> natural_safe k a b.
Proof.
  intros k a b. destruct k; unfold natural_safe_b, natural_safe, math_scalar_defined; cbn beta iota;
    repeat rewrite andb_true_iff; repeat rewrite Z.leb_le;
    try rewrite negb_true_iff; try rewrite Z.eqb_neq; intuition congruence.
Qed.
Theorem natural_run_exact : forall k a b r,
  natural_run k a b = Some r <-> natural_safe k a b /\ r = scalar_exact k a b.
Proof.
  intros k a b r. unfold natural_run. destruct (natural_safe_b k a b) eqn:S.
  - apply natural_safe_decision in S. rewrite math_scalar_run_exact. unfold natural_safe in *. tauto.
  - split; [discriminate|]. intros [H _]. apply natural_safe_decision in H. congruence.
Qed.
Theorem natural_result_member : forall k a b r,
  natural_run k a b = Some r -> 0 <= r.
Proof.
  intros k a b r E. apply natural_run_exact in E as [[A [B [D S]]] ->].
  destruct k; cbn [scalar_exact math_scalar_defined] in *; try lia; try nia.
  - rewrite Z.quot_div_nonneg by lia. apply Z.div_pos; lia.
  - apply Z.rem_nonneg; lia.
Qed.
Theorem natural_run_undefined : forall k a b,
  natural_run k a b = None <-> ~ natural_safe k a b.
Proof.
  intros k a b. split.
  - intros E Safe. assert (R : natural_run k a b = Some (scalar_exact k a b)).
    { apply natural_run_exact. auto. } congruence.
  - intros N. destruct (natural_run k a b) as [r|] eqn:E; [|reflexivity].
    apply natural_run_exact in E as [S _]. contradiction.
Qed.

Section NaturalMeaning.
Variable Abs : Type.
Variable I : interp Abs.
Local Abbreviation ev := (eval Abs I).
Local Abbreviation hs := (holds Abs I).
Lemma natural_le_meaning : forall rho w s a b x y,
  ev rho a = VZ x -> ev rho b = VZ y -> hs rho (scalar_test OLe w s a b) <-> x <= y.
Proof.
  intros rho w s a b x y X Y. unfold scalar_test,pred.
  cbn [strip_not holds eval map]. rewrite X,Y. cbn [prim_eval zv b2v].
  rewrite <- Z.leb_le. destruct (x <=? y); split; intro H; try reflexivity; discriminate.
Qed.
Theorem natural_membership_exact : forall rho a x,
  ev rho a = VZ x -> hs rho (natural_member a) <-> 0 <= x.
Proof. intros. unfold natural_member. eapply natural_le_meaning; [reflexivity|exact H]. Qed.
Theorem natural_conversion_membership : forall rho a x w s,
  ev rho a = VZ x -> hs rho (scalar_test OLe w s (Lit w s 0) a) <-> 0 <= x.
Proof. intros. eapply natural_le_meaning; [reflexivity|exact H]. Qed.
Theorem natural_own_obligations_exact : forall k rho a b x y,
  ev rho a = VZ x -> ev rho b = VZ y ->
  (hs rho (natural_member a) /\ hs rho (natural_member b) /\
   Forall (hs rho) (natural_own_obligations k a b)) <-> natural_safe k x y.
Proof.
  intros k rho a b x y A B. rewrite (natural_membership_exact rho a x A), (natural_membership_exact rho b y B).
  destruct k; unfold natural_own_obligations, natural_safe, math_scalar_defined; cbn beta iota; try unfold math_scalar_obligations; cbn beta iota;
    try rewrite scalar_forall_nil;
    try (rewrite scalar_forall_cons, scalar_forall_nil, (@scalar_nonzero_meaning Abs I rho 0 true b y B));
    try (unfold natural_subtraction; rewrite scalar_forall_cons, scalar_forall_nil,
          (natural_le_meaning rho 0 true b a y x B A)); tauto.
Qed.
Theorem natural_lowered_execution : forall k rho a b x y,
  ev rho a = VZ x -> ev rho b = VZ y ->
  hs rho (natural_member a) -> hs rho (natural_member b) ->
  Forall (hs rho) (natural_own_obligations k a b) ->
  exists r, natural_run k x y = Some r /\ 0 <= r /\
    ev rho (Prim (scalar_core_op k) 0 true [a;b]) = VZ r.
Proof.
  intros k rho a b x y A B MA MB O.
  assert (Safe : natural_safe k x y) by (apply (proj1 (natural_own_obligations_exact k rho a b x y A B)); auto).
  exists (scalar_exact k x y). assert (Run : natural_run k x y = Some (scalar_exact k x y)) by (apply natural_run_exact; auto).
  split; [exact Run|]. split; [eapply natural_result_member; exact Run|].
  eapply math_scalar_value_exact; [exact A|exact B|]. apply math_scalar_run_exact. unfold natural_safe in Safe. tauto.
Qed.

(* One-binder cases of the exact membership policy used by group closing.
   Group closing composes these under all binders with the de Bruijn index
   of each member in the whole group. *)
Theorem natural_universal_meaning : forall rho P,
  hs rho (PAll (TInt 0 true) (PImp (natural_member (Var 0)) P)) <->
  forall z, 0 <= z -> hs (VZ z::rho) P.
Proof.
  intros rho P. cbn [holds]. split.
  - intros H z Z. apply (H (VZ z)); [exists z; split; [reflexivity|constructor]|].
    apply (proj2 (natural_membership_exact (VZ z::rho) (Var 0) z eq_refl)); exact Z.
  - intros H v [z [-> _]] Member. apply H.
    apply (proj1 (natural_membership_exact (VZ z::rho) (Var 0) z eq_refl)); exact Member.
Qed.
Theorem natural_existential_meaning : forall rho P,
  hs rho (PEx (TInt 0 true) (PAnd (natural_member (Var 0)) P)) <->
  exists z, 0 <= z /\ hs (VZ z::rho) P.
Proof.
  intros rho P. cbn [holds]. split.
  - intros [v [[z [-> _]] [Member H]]]. exists z. split; [|exact H].
    apply (proj1 (natural_membership_exact (VZ z::rho) (Var 0) z eq_refl)); exact Member.
  - intros [z [Z H]]. exists (VZ z). split; [exists z; split; [reflexivity|constructor]|].
    split; [|exact H]. apply (proj2 (natural_membership_exact (VZ z::rho) (Var 0) z eq_refl)); exact Z.
Qed.
End NaturalMeaning.
Example natural_subtract_negative_refused : natural_run ScalarSub 3 4 = None.
Proof. reflexivity. Qed.
Example natural_subtract_zero : natural_run ScalarSub 4 4 = Some 0.
Proof. reflexivity. Qed.
Example natural_negative_operand_refused : natural_run ScalarAdd (-1) 3 = None.
Proof. reflexivity. Qed.
