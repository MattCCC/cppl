(* Source-bound proof-construction fragments from kernel/src/proof.cpp.
   Their computations use the existing checked de Bruijn operations; source
   admission is exact. This does not claim an unrestricted C++ frontend. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import Syntax Semantics Checker Certificate NativeBoxSource
  CheckedSubstitution NativeRuleControl NativePredicateExecution.
Import ListNotations.
Local Open Scope string_scope.
Definition induction_base_source : list string := [
  "Proposition induction_base(const IntType& binder, const Proposition& body) {";
  "    return instantiate(body, Term::literal(binder, 0));";
  "}"
].

Definition induction_step_source : list string := [
  "Proposition induction_step(const IntType& binder, const Proposition& body) {";
  "    const Term n = Term::variable(VarIndex{0});";
  "    const Term successor = Term::primitive(PrimOp::AddWrap, binder, {n, Term::literal(binder, 1)});";
  "    const Term below_maximum = Term::primitive(PrimOp::Less, binder, {n, Term::literal(binder, maximum_value(binder))});";
  "    Proposition next = instantiate(shift(body, 1, 1), successor);";
  "    return Proposition::for_all(";
  "        Type{binder},";
  "        Proposition::implication(predicate(below_maximum, true), Proposition::implication(body, std::move(next))));";
  "}"
].

Definition existential_premise_source : list string := [
  "Proposition existential_premise(const Exists& existential, const Proposition& goal) {";
  "    return Proposition::for_all(existential.binder, Proposition::implication(*existential.body, shift(goal, 1, 0)));";
  "}"
].

Definition premise_base (src : list string) m w P : option prop :=
  if lines_eqb src induction_base_source then checked_ind_base m w P else None.
Definition premise_step (src : list string) m w P : option prop :=
  if lines_eqb src induction_step_source then checked_ind_step m w P else None.
Definition premise_exists (src : list string) m T B P : option prop :=
  if lines_eqb src existential_premise_source then
    lift1 (fun Q => PAll T (PImp B Q)) (checked_pshift m 1 0 P)
  else None.
Theorem premise_base_refines : forall src m w P R,
  premise_base src m w P = Some R -> src = induction_base_source /\ R = ind_base w P.
Proof.
  intros src m w P R E. unfold premise_base in E.
  destruct (lines_eqb src induction_base_source) eqn:S; [|discriminate].
  split; [now apply lines_eqb_exact|now apply checked_ind_base_refines in E].
Qed.
Theorem premise_step_refines : forall src m w P R,
  premise_step src m w P = Some R -> src = induction_step_source /\ R = ind_step w P.
Proof.
  intros src m w P R E. unfold premise_step in E.
  destruct (lines_eqb src induction_step_source) eqn:S; [|discriminate].
  split; [now apply lines_eqb_exact|now apply checked_ind_step_refines in E].
Qed.
Theorem premise_exists_refines : forall src m T B P R,
  premise_exists src m T B P = Some R -> src = existential_premise_source /\ R = PAll T (PImp B (pshift 1 0 P)).
Proof.
  intros src m T B P R E. unfold premise_exists in E.
  destruct (lines_eqb src existential_premise_source) eqn:S; [|discriminate].
  split; [now apply lines_eqb_exact|].
  destruct (checked_pshift m 1 0 P) as [Q|] eqn:Qeq; cbn [lift1] in E; [|discriminate].
  apply checked_pshift_refines in Qeq. inversion E; subst. reflexivity.
Qed.
