From CppL Require Import EvidenceReplay ReplayLimits ReplayNormalization ReplayExecution.
From CppL Require TypedLawReplay KernelFuel Semantics Linear CollectionTerms.

Theorem typed_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    atom p e, TypedLawReplay.uniform p e = true ->
    replay_execution_check C p e = true ->
    Semantics.holds (Linear.m_carrier C M) (Linear.m_interp C M) nil p /\
    TypedLawReplay.body atom p.
Proof.
  intros C M atom p e U R. split.
  - exact (replay_execution_check_sound C M p e R).
  - apply replay_execution_check_exact in R.
    unfold KernelFuel.kernel_check_at_normal, KernelFuel.kernel_check_with_fuels in R.
    eapply (TypedLawReplay.typed_checked atom C); eauto.
Qed.
Print Assumptions typed_execution_sound.

Theorem selection_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    atom p e H P Q R,
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    TypedLawReplay.sufficient_goal P Q -> TypedLawReplay.selected_context H Q R ->
    TypedLawReplay.component_projection (H -> R)
      (TypedLawReplay.interpret atom (TypedLawReplay.branch_body p)) ->
    H -> P.
Proof.
  intros C M atom p e H P Q R U E L S A.
  apply (TypedLawReplay.selection_replay H P Q R L S).
  apply (proj2 (TypedLawReplay.component_projection_sound _ _ A)).
  apply TypedLawReplay.branch_body_exact.
  exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions selection_execution_sound.

Theorem propositional_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    slots s p e, TypedLawReplay.pure_check slots s p = true ->
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    forall valuation, TypedLawReplay.meaning valuation s.
Proof.
  intros C M slots s p e A U E.
  apply (TypedLawReplay.pure_check_sound _ _ _ A).
  intro atom. exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions propositional_execution_sound.

Theorem propositional_application_execution : forall (C : Linear.context) (M : Linear.model C)
    arity hs q args slots given result goal e,
    TypedLawReplay.pure_apply arity hs q args slots given result goal = true ->
    (forall v, TypedLawReplay.meaning v (TypedLawReplay.pure_statement hs q)) ->
    TypedLawReplay.uniform goal e = true -> replay_execution_check C goal e = true ->
    forall v, TypedLawReplay.meaning v (TypedLawReplay.pure_statement given result).
Proof.
  intros C M arity hs q args slots given result goal e A prior U E.
  apply (TypedLawReplay.pure_apply_sound _ _ _ _ _ _ _ _ A prior).
  intro atom. exact (proj2 (typed_execution_sound C M atom goal e U E)).
Qed.
Print Assumptions propositional_application_execution.

(* SCHEMA-070 to SCHEMA-073. The extracted check of a written proof. *)
Print Assumptions TypedLawReplay.pure_cut_sound.

Theorem rigid_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    ctx r p e, TypedLawReplay.rigid_check ctx r p = true ->
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    TypedLawReplay.rigid_valid r.
Proof.
  intros C M ctx r p e A U E.
  apply (TypedLawReplay.rigid_check_sound _ _ _ A).
  intro atom. exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions rigid_execution_sound.

Theorem rigid_application_execution : forall (C : Linear.context) (M : Linear.model C)
    formals prior args ctx r p e,
    TypedLawReplay.rigid_apply formals prior args ctx r p = true ->
    TypedLawReplay.rigid_valid prior ->
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    TypedLawReplay.rigid_valid r.
Proof.
  intros C M formals prior args ctx r p e A V U E.
  apply (TypedLawReplay.rigid_apply_sound _ _ _ _ _ _ A V).
  intro atom. exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions rigid_application_execution.

Theorem equation_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    ctx r p e, TypedLawReplay.eq_check ctx r p = true ->
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    TypedLawReplay.eq_valid r.
Proof.
  intros C M ctx r p e A U E.
  apply (TypedLawReplay.eq_check_sound _ _ _ A).
  intro atom. exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions equation_execution_sound.

Theorem equation_application_execution : forall (C : Linear.context) (M : Linear.model C)
    formals prior args ctx r p e,
    TypedLawReplay.eq_apply formals prior args ctx r p = true ->
    TypedLawReplay.eq_valid prior ->
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    TypedLawReplay.eq_valid r.
Proof.
  intros C M formals prior args ctx r p e A V U E.
  apply (TypedLawReplay.eq_apply_sound _ _ _ _ _ _ A V).
  intro atom. exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions equation_application_execution.

Theorem equation_fact_execution : forall (C : Linear.context) (M : Linear.model C)
    ctx r p e, TypedLawReplay.eq_fact ctx r p = true ->
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    TypedLawReplay.eq_valid r.
Proof.
  intros C M ctx r p e A U E.
  apply (TypedLawReplay.eq_fact_sound _ _ _ A).
  intro atom. exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions equation_fact_execution.

(* SCHEMA-022. Interpret each saturated argument list as a tuple.
   The first evaluation produces the function used by the second. *)
Theorem returned_application_execution : forall (C : Linear.context) (M : Linear.model C)
    atom p e (A B R : Type) (f : A -> B -> R) a b x y,
    TypedLawReplay.uniform p e = true ->
    replay_execution_check C p e = true ->
    (TypedLawReplay.body atom p -> a = b /\ x = y) ->
    f a x = f b y.
Proof.
  intros C M atom p e A B R f a b x y U E H.
  apply TypedLawReplay.binary_congruence. apply H.
  exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions returned_application_execution.

Theorem branch_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    p e P, TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    TypedLawReplay.branch_tree P (TypedLawReplay.branch_body p) -> P.
Proof.
  intros C M p e P U E B. apply (TypedLawReplay.branch_tree_sound _ _ B).
  intro atom. apply TypedLawReplay.branch_body_exact.
  exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions branch_execution_sound.
Theorem combined_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    p e P, TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    TypedLawReplay.combined P (TypedLawReplay.branch_body p) -> P.
Proof.
  intros C M p e P U E B. apply (TypedLawReplay.combined_sound _ _ B).
  intro atom. apply TypedLawReplay.branch_body_exact.
  exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions combined_execution_sound.
Theorem scalar_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    p e, TypedLawReplay.scalar_goal p = true ->
    replay_execution_check C p e = true ->
    Semantics.holds (Linear.m_carrier C M) (Linear.m_interp C M) nil p.
Proof.
  intros C M p e _ E. exact (replay_execution_check_sound C M p e E).
Qed.
Print Assumptions scalar_execution_sound.

(* SCHEMA-010,026,031. The execution checker must have accepted the
   original sequent. Opening its prefix supplies no extra hypotheses. *)
From Stdlib Require ZArith.
Theorem finite_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    p e rho upper n property,
    TypedLawReplay.scalar_goal p = true ->
    replay_execution_check C p e = true ->
    TypedLawReplay.finite_prefix (Linear.m_carrier C M) (Linear.m_interp C M)
      nil p rho (TypedLawReplay.finite_exists upper property) ->
    Semantics.eval (Linear.m_carrier C M) (Linear.m_interp C M) rho upper =
      Semantics.VZ (BinInt.Z.of_nat n) ->
    exists i : TypedLawReplay.finite_fiber n,
      Semantics.holds (Linear.m_carrier C M) (Linear.m_interp C M)
        (cons (Semantics.VZ (BinInt.Z.of_nat (proj1_sig i))) rho) property.
Proof.
  intros C M p e rho upper n property S E F B.
  apply (proj1 (TypedLawReplay.finite_replay_guard _ _ _ _ _ property B)).
  exact (TypedLawReplay.finite_replay_prefix _ _ _ _ _ _ F (scalar_execution_sound C M p e S E)).
Qed.
Print Assumptions finite_execution_sound.

Theorem finite_symbolic_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    atom p e P, TypedLawReplay.uniform p e = true ->
    replay_execution_check C p e = true ->
    TypedLawReplay.finite_projection P (TypedLawReplay.body atom p) -> P.
Proof.
  intros C M atom p e P U E F.
  apply (proj2 (TypedLawReplay.finite_symbolic_sound _ _ F)).
  exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions finite_symbolic_execution_sound.

Theorem component_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    atom p e P, TypedLawReplay.uniform p e = true ->
    replay_execution_check C p e = true ->
    TypedLawReplay.component_projection P (TypedLawReplay.body atom p) -> P.
Proof.
  intros C M atom p e P U E F.
  apply (proj2 (TypedLawReplay.component_projection_sound _ _ F)).
  exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions component_execution_sound.

Theorem indexed_return_execution : forall (C : Linear.context) (M : Linear.model C)
    atom p e (I : Type) (A B : I -> Type) (f : forall i, A i -> B i)
    (P : forall i, B i -> Prop) i (a : A i),
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    TypedLawReplay.component_projection ((exists y, P i y) \/ P i (f i a))
      (TypedLawReplay.body atom p) -> exists y, P i y.
Proof.
  intros C M atom p e I A B f P i a U E H.
  apply (component_execution_sound C M atom p e _ U E).
  exact (TypedLawReplay.CP_trans _ _ _
    (TypedLawReplay.indexed_return_instance I A B f P i a) H).
Qed.
Print Assumptions indexed_return_execution.

Theorem witness_block_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    (I : Type) (atom : I -> Syntax.prop -> Prop) p e P R (Q : Prop),
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    TypedLawReplay.witness_block P I R ->
    (forall i, TypedLawReplay.body (atom i) p <-> (R i -> Q)) ->
    P -> Q.
Proof.
  intros C M I atom p e P R Q U E W F.
  apply (proj2 (TypedLawReplay.witness_block_fresh _ _ _ Q W)).
  intro i. apply (proj1 (F i)).
  exact (proj2 (typed_execution_sound C M (atom i) p e U E)).
Qed.
Print Assumptions witness_block_execution_sound.

(* SCHEMA-029. A replayed structural proof that reads the identity of two
   finite indices and the equation of their values as one atom proves the
   claim under either of them. *)
Theorem finite_index_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    atom p e n (i j : TypedLawReplay.finite_fiber n) (Q : Prop),
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    (TypedLawReplay.body atom p -> proj1_sig i = proj1_sig j -> Q) ->
    (i = j -> Q) /\ (proj1_sig i = proj1_sig j -> Q).
Proof.
  intros C M atom p e n i j Q U E F.
  pose proof (F (proj2 (typed_execution_sound C M atom p e U E))) as G.
  split.
  - intro H. apply G. exact (proj1 (TypedLawReplay.finite_index_by_value n i j) H).
  - exact G.
Qed.
Print Assumptions finite_index_execution_sound.

(* SCHEMA-010. A subtype of finite indices is still identified by the
   natural value, as long as its restriction has unique proofs. *)
Theorem restricted_index_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    atom p e n (D : TypedLawReplay.finite_fiber n -> Prop)
    (x y : {i : TypedLawReplay.finite_fiber n | D i}) (Q : Prop),
    (forall i (a b : D i), a = b) ->
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    (TypedLawReplay.body atom p -> proj1_sig (proj1_sig x) = proj1_sig (proj1_sig y) -> Q) ->
    x = y -> Q.
Proof.
  intros C M atom p e n D x y Q P U E F H.
  apply (F (proj2 (typed_execution_sound C M atom p e U E))).
  exact (proj1 (TypedLawReplay.restricted_finite_by_value n D P x y) H).
Qed.
Print Assumptions restricted_index_execution_sound.

(* SCHEMA-007. A replayed proof of both cases of a Boolean parameter
   proves the claim at every Boolean value. *)
Theorem boolean_cases_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    atom p e (P : bool -> Prop),
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    (TypedLawReplay.body atom p -> P true /\ P false) -> forall b, P b.
Proof.
  intros C M atom p e P U E F.
  apply (proj2 (TypedLawReplay.boolean_cases P)).
  exact (F (proj2 (typed_execution_sound C M atom p e U E))).
Qed.
Print Assumptions boolean_cases_execution_sound.

(* SCHEMA-007. The extracted check of a `bool` split: an accepted replay of
   the conjunction of cases proves the Law at every value of its flags. *)
Theorem case_split_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    ctx hs q p e, TypedLawReplay.case_split_check ctx hs q p = true ->
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    forall pv fv bv, TypedLawReplay.case_meaning pv fv bv (TypedLawReplay.case_statement hs q).
Proof.
  intros C M ctx hs q p e A U E.
  apply (TypedLawReplay.case_split_check_sound _ _ _ _ A).
  intro atom. exact (proj2 (typed_execution_sound C M atom p e U E)).
Qed.
Print Assumptions case_split_execution_sound.

(* SCHEMA-029. The extracted decision of finite-index identification: the
   conclusion holds at every value of the indices satisfying the premises. *)
Print Assumptions TypedLawReplay.index_check_sound.

(* SCHEMA-060, CXXTYPE-016. The extracted decision of a whole equality of two
   sequences: equal sizes and equal reads, each read under its own bound or
   as the arm of a total branch. Reads alone do not decide it. *)
Print Assumptions TypedLawReplay.sequence_check_sound.
Print Assumptions CollectionTerms.listing_check_sound.
Print Assumptions CollectionTerms.domain_check_sound.
Print Assumptions CollectionTerms.set_check_sound.
Print Assumptions CollectionTerms.map_check_sound.
Print Assumptions TypedLawReplay.sequence_empty_sound.
Print Assumptions TypedLawReplay.guarded_reads_need_sizes.

(* SCHEMA-029, SCHEMA-068. A replayed structural proof whose required
   equations are replaced by conditions that imply them, or by the disjunction
   of the condition and the equation where an assumption states it, proves the
   sequent that was read. *)
Theorem stated_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    atom p e (L : Type) (same : L -> L -> bool) (meaning sufficient : L -> Prop) hs q,
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    (forall l, sufficient l -> meaning l) ->
    (TypedLawReplay.body atom p ->
       List.Forall (TypedLawReplay.equational_meaning meaning) hs ->
       TypedLawReplay.required same meaning sufficient
         (List.flat_map TypedLawReplay.given_equations hs) q) ->
    List.Forall (TypedLawReplay.equational_meaning meaning) hs ->
    TypedLawReplay.equational_meaning meaning q.
Proof.
  intros C M atom p e L same meaning sufficient hs q U E S R.
  apply (TypedLawReplay.stated_sequent_sound same meaning sufficient S hs q).
  exact (R (proj2 (typed_execution_sound C M atom p e U E))).
Qed.
Print Assumptions stated_execution_sound.
Print Assumptions TypedLawReplay.assumption_required.

(* SCHEMA-089, SCHEMA-091. The extracted decision of the terminal edges
   `induction` and `instance` after their steps: the goal holds in every
   environment of the context that satisfies the premises, given the
   earlier claims the steps name, the chain of the induction type and the
   typing of the operations. *)
Print Assumptions TypedLawReplay.terminal_check_sound.
Print Assumptions TypedLawReplay.induction_check_sound.
Print Assumptions TypedLawReplay.instance_check_sound.
Print Assumptions TypedLawReplay.induction_edge.
Print Assumptions TypedLawReplay.chain_induction.
Print Assumptions TypedLawReplay.induction_substitution.
Print Assumptions TypedLawReplay.premise_instance.

(* SCHEMA-086 to SCHEMA-088. The extracted decision of a Law over typed
   quotients: the earlier claims make each relation an equivalence and
   each lift the Law uses independent of the representatives, and the Law
   observes quotient values only by their equality and their lifts, so the
   opened Law has one truth value for related representatives and states
   a property of the classes. A component of a constructed pair is its part. *)
Print Assumptions TypedLawReplay.quotient_check_sound.
Print Assumptions TypedLawReplay.quotient_equivalence.
Print Assumptions TypedLawReplay.independence_all.
Print Assumptions TypedLawReplay.qform_sound.
Print Assumptions TypedLawReplay.class_reading.
Print Assumptions TypedLawReplay.pair_components.
Print Assumptions TypedLawReplay.pair_sigma.

(* SCHEMA-076. A replayed structural proof over reads witnessed by guards
   states one proposition whatever a read means outside its bound. *)
Theorem guarded_read_execution_sound : forall (C : Linear.context) (M : Linear.model C)
    atom p e (V : Type) (v : nat -> bool) (a : nat -> list V -> bool) depth f
    (rd1 rd2 : nat -> nat -> V) (Q : bool -> Prop),
    TypedLawReplay.uniform p e = true -> replay_execution_check C p e = true ->
    TypedLawReplay.gcheck depth nil f = true ->
    (forall c r, v c = true -> rd1 c r = rd2 c r) ->
    (TypedLawReplay.body atom p -> Q (TypedLawReplay.geval v a rd1 f)) ->
    Q (TypedLawReplay.geval v a rd2 f).
Proof.
  intros C M atom p e V v a depth f rd1 rd2 Q U E G A F.
  rewrite <- (TypedLawReplay.guard_reads_sound v a rd1 rd2 A depth f nil G).
  - exact (F (proj2 (typed_execution_sound C M atom p e U E))).
  - intros w c N. destruct w; discriminate.
Qed.
Print Assumptions guarded_read_execution_sound.

(* Reader rules: observations under an existential, function calls in
   quotient Laws, congruence at rigid types, scalar conversions. *)
Print Assumptions TypedLawReplay.observed_call_witness.
Print Assumptions TypedLawReplay.quotient_call_slots.
Print Assumptions TypedLawReplay.congruence_derivable_sound.
Print Assumptions TypedLawReplay.integer_conversion_embedding.
Print Assumptions TypedLawReplay.natural_conversion_inverse.
Print Assumptions TypedLawReplay.finite_index_congruence.
Print Assumptions TypedLawReplay.finite_index_transport.
Print Assumptions TypedLawReplay.restricted_carrier.

(* SCHEMA-094 (RFC 0067). The congruent scalar reading: a sufficient
   condition implies the equality it replaces, a read of equal collections
   at equal indices is one value whatever its witness, and a sequent whose
   required equality is replaced by a condition that implies it is stronger. *)
Print Assumptions TypedLawReplay.sufficient_sound.
Print Assumptions TypedLawReplay.read_congruence.
Print Assumptions TypedLawReplay.read_witness_irrelevant.
Print Assumptions TypedLawReplay.sufficient_strengthening.

Print Assumptions replay_check_checked.
Print Assumptions replay_normalization_refines.
Print Assumptions replay_normalization_refines_at.
Print Assumptions bounded_certificate_checked.
Print Assumptions replay_linear_checked.
Print Assumptions replay_admit_valid.
Print Assumptions replay_signature_ok.
Print Assumptions replay_body_typed.
Print Assumptions replay_proven_exact.
Print Assumptions replay_relative_exact.
Print Assumptions replay_trusted_exact.
Print Assumptions replay_run_checked.
Print Assumptions replay_check_sound.
Print Assumptions replay_proven_sound.
Print Assumptions replay_relative_sound.
Print Assumptions bounded_certificate_exact.
Print Assumptions bounded_add_terms_preserves_width.
Print Assumptions bounded_certificate_sound.
Print Assumptions replay_proven_iff.
Print Assumptions replay_relative_iff.
Print Assumptions replay_rejected_iff.
Print Assumptions replay_run_iff.
Print Assumptions replay_run_length.
Print Assumptions replay_run_nth.
Print Assumptions replay_goal_entailment.
Print Assumptions replay_relative_entails.
Print Assumptions replay_one_valid.
Print Assumptions replay_all_valid.
Print Assumptions replay_document_valid.
Print Assumptions replay_lookup_missing.
Print Assumptions replay_admit_order.
Print Assumptions replay_admit_unique.
Print Assumptions replay_type_matches_exact.
Print Assumptions bounded_add_terms_value.
Print Assumptions replay_type_budget_bounds.
Print Assumptions replay_nominal_budget_bounds.
Print Assumptions replay_system_rows_bounded.
Print Assumptions replay_system_disjunctions_bounded.
Print Assumptions replay_check_structural.
Print Assumptions replay_linear_system_bounded.
Print Assumptions replay_list_matches_length.
Print Assumptions replay_row_matches_coefficients.
Print Assumptions replay_system_matches_shape.
Print Assumptions replay_execution_context_exact.
Print Assumptions replay_execution_prepare_exact.
Print Assumptions replay_execution_normal_exact.
Print Assumptions replay_execution_certificate_exact.
Print Assumptions replay_execution_arithmetic_exact.
Print Assumptions replay_execution_check_exact.
Print Assumptions replay_execution_check_sound.
Print Assumptions replay_execution_one_valid.
Print Assumptions replay_execution_run_checked.
Print Assumptions replay_execution_run_length.
Print Assumptions replay_execution_run_valid.
Print Assumptions replay_execution_run_iff.
Print Assumptions replay_execution_run_nth.
Print Assumptions replay_execution_run_no_extra_result.
Print Assumptions replay_execution_trusted_exact.
Print Assumptions replay_execution_unnamed_rejected.
Print Assumptions replay_execution_missing_proof_relative_rejected.
From CppL Require Import ReplayInventory.
Print Assumptions replay_bound_inventory_exact.
Print Assumptions replay_bound_inventory_context_refusal.
Print Assumptions replay_bound_inventory_claim_refusal.
Print Assumptions replay_bound_inventory_valid.
Print Assumptions replay_bound_inventory_claim_sound.
Print Assumptions replay_bound_inventory_no_rejected.
Print Assumptions replay_bound_inventory_length.
Print Assumptions replay_execution_build_fact_budget.
Print Assumptions replay_execution_arithmetic_fact_budget.
From CppL Require NativeFactorMap NativePolynomialExecution.
Print Assumptions NativeFactorMap.factor_mutate_defined.
Print Assumptions NativeFactorMap.factor_mutate_projects.
Print Assumptions NativeFactorMap.factor_finish_matches_ins.
Print Assumptions NativeFactorMap.factor_execute_rows_sorted.
Print Assumptions NativePolynomialExecution.execute_ins_at_refines.
Print Assumptions NativePolynomialExecution.execute_accumulate_sorted_at.
From CppL Require NativeTermOrder NativeComparatorSource.
Print Assumptions NativeTermOrder.term_order_code_exact.
Print Assumptions NativeTermOrder.degree_order_strict_weak.
Print Assumptions NativeFactorMap.native_factor_order_strict_weak.
Print Assumptions NativeFactorMap.factor_order_agrees_exact.
Print Assumptions NativeFactorMap.factor_sorted_search_guard.
Print Assumptions NativeComparatorSource.execute_compare_dispatch_exact.
Print Assumptions NativeComparatorSource.compare_index_no_bad_subscript.
Print Assumptions NativeComparatorSource.factor_source_strict_weak.
From CppL Require NativeTypeSpelling NativeTermIdentity.
Print Assumptions NativeTypeSpelling.type_order_key_injective.
Print Assumptions NativeTermIdentity.term_compare_equal_exact.
Print Assumptions NativeTermIdentity.degree_compare_equal_exact.
Print Assumptions NativeTermIdentity.term_eqb_exact.
Print Assumptions NativeTermIdentity.prop_eqb_exact.
Print Assumptions NativeTermIdentity.type_eqb_exact.
Print Assumptions NativeFactorMap.factor_compare_native_exact.
Print Assumptions NativeFactorMap.factor_order_guard_always.
Print Assumptions NativeFactorMap.factor_native_map_write_wf.
Print Assumptions NativeFactorMap.factor_native_map_erase_wf.
Print Assumptions NativeFactorMap.factor_import_native_wf.
Print Assumptions NativeFactorMap.factor_execute_rows_sorted_no_order_refusal.

From CppL Require NativeReplayStorage.
Print Assumptions NativeReplayStorage.replay_release_interval_exact.
Print Assumptions NativeReplayStorage.replay_scope_refusal_heap.
Print Assumptions NativeReplayStorage.replay_scope_caller_clean.
Print Assumptions NativeReplayStorage.replay_decision_releases_caller.
