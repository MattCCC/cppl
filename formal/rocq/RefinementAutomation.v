(* Opt-in tactics. All results are ordinary Rocq proof terms checked by the
   kernel. No tactic changes the semantic model, grants trust, or solves a
   goal by importing facts from a native execution trace. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution RefinementTrace RefinementComputation
  RefinementTranslation RefinementControlFlow RefinementModules RefinementVersions RefinementPipeline RefinementFrame RefinementBoundaries.
Import TraceRefinement ComputationRefinement.

Ltac refinement_guards := repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H as [? ?]
  | H : (_ || _)%bool = false |- _ => apply orb_false_iff in H as [? ?]
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : Nat.ltb _ _ = true |- _ => apply Nat.ltb_lt in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H
  | H : Some _ = Some _ |- _ => injection H; clear H; intros; subst
  | H : None = Some _ |- _ => discriminate H
  | H : Some _ = None |- _ => discriminate H
  end.
Ltac refinement_arithmetic := refinement_guards; first [solve [lia] | solve [nia]].
Ltac refinement_decompose := repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : exists _, _ |- _ => destruct H
  end.
Ltac refinement_local_contract := first
  [ solve [eapply pure_contract; eauto]
  | solve [eapply bind_contract; eauto]
  | solve [eapply choose_contract; eauto]
  | solve [eapply handle_contract; eauto]
  | solve [eapply scoped_contract; eauto]
  | solve [eapply noexcept_contract; eauto]
  | solve [eapply contract_compose; eauto] ].
Ltac refinement_compose := first
  [ solve [eapply simulation_identity]
  | solve [eapply simulation_compose; eauto]
  | solve [eapply refine_compose; eauto]
  | solve [eapply trace_append; eauto]
  | solve [eapply trace_one; eauto]
  | solve [eapply trace_invariant; eauto] ].
Ltac refinement_inventory := first
  [ solve [apply TranslationRefinement.same_inventory_exact; assumption]
  | solve [apply TranslationRefinement.uniqueb_exact; assumption]
  | solve [apply TranslationRefinement.subsetb_exact; assumption]
  | solve [eapply ModulesRefinement.closed_actual; eauto] ].
Ltac refinement_induction_on x := induction x; cbn in *; refinement_guards;
  try solve [eauto | congruence | lia].
