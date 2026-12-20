(* Choose orders independently in facts and the goal. The second
   reading of nonlinear operands may use a different order from the
   first reading. No selection can supply a value or skip a failure. *)
From Stdlib Require Import List.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxPlatform NativeCxxOperandSelection
  NativeKernelObjects NativeKernelEncoding NativeKernelInterface NativeKernelLinear NativeKernelLinearMembers
  NativeKernelBuilderTargets NativeKernelBuilderQueries NativeKernelFactTargets
  NativeKernelHelperSelection NativeKernelMemberOrder NativeKernelOutsideOrder
  NativeKernelTruthTargets NativeKernelTruthRecursion NativeKernelUnboundedOrder
  NativeKernelLinearProduct NativeKernelLinearSystem NativeKernelLinearSystemRefuted
  NativeKernelLinearSystemMain NativeKernelCheckRefinement NativeKernelAdmissionQueries.

Record value_order := ValueOrder {
  range_order : selection;
  cast_order : selection;
  type_order : option selection
}.

Definition read_with E plan := evaluate_term
  (builder_for E (range_order plan) (cast_order plan) (type_order plan)).

Lemma scheduled_values : forall ds L G E plan r, value_via ds L G (read_with E plan) r.
Proof.
  intros ds L G E [bounds conversions types] r.
  exact (recursive_values ds L G E bounds conversions types r).
Qed.

Record condition_order := ConditionPlan {
  direct_values : value_order;
  boolean_values : value_order;
  exact_values : value_order;
  product_values : value_order;
  exact_order : selection;
  inside_order : selection;
  outside_order : selection
}.

Definition exact_with E plan :=
  unbounded_with_values E (exact_order plan) (read_with E (exact_values plan)).

Definition product_with E plan := product_call E (read_with E (product_values plan)).

Definition test_with E plan :=
  live_truth E (read_with E (boolean_values plan)) (exact_with E plan)
    (helper_call bound_body (inside_order plan) E)
    (helper_call outside_body (outside_order plan) E) (product_with E plan).

Lemma scheduled_exact : forall ds L G E plan, exact_via ds L G (exact_with E plan).
Proof.
  intros ds L G E plan. exact (selected_operand_reads ds L G E (exact_order plan) _
    (scheduled_values ds L G E (exact_values plan))).
Qed.

Lemma scheduled_product : forall ds L G E plan, product_via ds L G (product_with E plan).
Proof.
  intros ds L G E plan. exact (product_from_values ds L G E _
    (scheduled_values ds L G E (product_values plan))).
Qed.

Lemma outside_from_order : forall ds L G E pick, outside_via ds L G (helper_call outside_body pick E).
Proof.
  intros ds L G E pick N n c0 r St a e b w s.
  exact (selected_outside pick ds L G N n c0 r St a e b w s E).
Qed.

Theorem scheduled_truth : forall ds L G E plan, truth_via ds L G (test_with E plan).
Proof.
  intros ds L G E plan.
  exact (truth_from_calls E _ _ _ _ _ ds L G
    (scheduled_values ds L G E (boolean_values plan)) (scheduled_exact ds L G E plan)
    (bound_from_order ds L G E (inside_order plan)) (outside_from_order ds L G E (outside_order plan))
    (scheduled_product ds L G E plan)).
Qed.

Definition add_with E plan :=
  proposition_call (fact_code E (read_with E (direct_values plan)) (test_with E plan)).
Definition negate_with E plan :=
  proposition_call (refuted_code E (read_with E (direct_values plan)) (test_with E plan)).

Theorem scheduled_fact : forall ds L G E plan,
  translates ds L G (add_with E plan)
    (Linear.fact (signature_of ds) (body_of ds) G (S (max_term_depth L))).
Proof.
  intros ds L G E plan. exact (fact_from_calls ds L G E normalizer _ _
    (scheduled_values ds L G E (direct_values plan)) (scheduled_truth ds L G E plan)).
Qed.

Theorem scheduled_refutation : forall ds L G E plan,
  translates ds L G (negate_with E plan)
    (Linear.refuted (signature_of ds) (body_of ds) G (S (max_term_depth L))).
Proof.
  intros ds L G E plan. exact (refuted_from_calls ds L G E normalizer _ _
    (scheduled_values ds L G E (direct_values plan)) (scheduled_truth ds L G E plan)).
Qed.

Definition selected_conditions E admission facts goal :=
  translation_dispatch E (admission_call E admission) (add_with E facts) (negate_with E goal).

Theorem queried_conditions : forall admission facts goal,
  translation_with (fun E => admission_call E admission)
    (fun E => add_with E facts) (fun E => negate_with E goal).
Proof.
  intros admission facts goal. apply translation_from_calls.
  - apply selected_admission.
  - intros ds L G E. exact (scheduled_fact ds L G E facts).
  - intros ds L G E. exact (scheduled_refutation ds L G E goal).
Qed.
