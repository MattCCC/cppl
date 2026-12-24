(* Source-bound proof-construction fragments from kernel/src/proof.cpp.
   Their computations use the existing checked de Bruijn operations; source
   admission is exact. This does not claim an unrestricted C++ frontend. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import Syntax Semantics Checker Certificate NativeBoxSource
  CheckedSubstitution NativeRuleControl NativePredicateExecution NativeNaturalInduction.
Import ListNotations.
Local Open Scope string_scope.
Definition natural_guard_source : list string := [
  "Proposition natural_guard(const Term& n) {";
  "    return predicate(Term::primitive(PrimOp::LessEqual, kMathInteger, {Term::literal(kMathInteger, 0), n}), true);";
  "}"
].

Definition strip_natural_guard_source : list string := [
  "std::optional<Proposition> strip_natural_guard(const Proposition& body, std::uint32_t index) {";
  "    if (const auto* all = std::get_if<Forall>(&body.node)) {";
  "        if (index == std::numeric_limits<std::uint32_t>::max())";
  "            return std::nullopt;";
  "        auto rest = strip_natural_guard(*all->body, index + 1);";
  "        if (rest) {";
  "            const Type& binder = all->binder;";
  "            return Proposition::for_all(binder, std::move(*rest));";
  "        }";
  "        return std::nullopt;";
  "    }";
  "    if (const auto* implication = std::get_if<Implies>(&body.node)) {";
  "        if (*implication->premise == natural_guard(Term::variable(VarIndex{index}))) {";
  "            return *implication->conclusion;";
  "        }";
  "        auto rest = strip_natural_guard(*implication->conclusion, index);";
  "        if (rest) {";
  "            const Proposition& premise = *implication->premise;";
  "            return Proposition::implication(premise, std::move(*rest));";
  "        }";
  "    }";
  "    return std::nullopt;";
  "}"
].

Definition induction_motive_source : list string := [
  "std::optional<Proposition> induction_motive(const IntType& binder, const Proposition& body) {";
  "    if (is_machine(binder) && binder.signedness == Signedness::Unsigned)";
  "        return body;";
  "    if (is_unbounded(binder))";
  "        return strip_natural_guard(body, 0);";
  "    return std::nullopt;";
  "}"
].

Definition induction_base_source : list string := [
  "Proposition induction_base(const IntType& binder, const Proposition& body) {";
  "    return instantiate(body, Term::literal(binder, 0));";
  "}"
].

Definition induction_step_source : list string := [
  "Proposition induction_step(const IntType& binder, const Proposition& body) {";
  "    const Term n = Term::variable(VarIndex{0});";
  "    const Term successor = Term::primitive(PrimOp::AddWrap, binder, {n, Term::literal(binder, 1)});";
  "    Proposition range =";
  "        is_unbounded(binder)";
  "            ? natural_guard(n)";
  "            : predicate(Term::primitive(PrimOp::Less, binder, {n, Term::literal(binder, maximum_value(binder))}), true);";
  "    Proposition next = instantiate(shift(body, 1, 1), successor);";
  "    Type binder_type{binder};";
  "    return Proposition::for_all(";
  "        std::move(binder_type),";
  "        Proposition::implication(std::move(range), Proposition::implication(body, std::move(next))));";
  "}"
].

Definition existential_premise_source : list string := [
  "Proposition existential_premise(const Exists& existential, const Proposition& goal) {";
  "    return Proposition::for_all(existential.binder, Proposition::implication(*existential.body, shift(goal, 1, 0)));";
  "}"
].

(* The bodies above, statement for statement, over an IntType of width w and
   signedness s. is_unbounded is width 0 signed, is_machine is int_ok w. The
   traversal in strip_natural_guard is checked_strip_nat_guard. *)
Definition construct_natural_guard n : prop :=
  pred (Prim OLe 0 true [Lit 0 true 0%Z; n]) true.
Definition construct_motive m w s Q : option prop :=
  if int_ok w && negb s then Some Q
  else if Nat.eqb w 0 && s then checked_strip_nat_guard m 0 Q
  else None.
Definition construct_base m w s B : option prop := checked_pinst m (Lit w s 0%Z) 0 B.
Definition construct_range w s n : prop :=
  if Nat.eqb w 0 && s then construct_natural_guard n
  else pred (Prim OLt w s [n; Lit w s (max_int w s)]) true.
Definition construct_step m w s B : option prop :=
  match checked_pshift m 1 1 B with
  | Some shifted =>
      lift1 (fun next => PAll (TInt w s) (PImp (construct_range w s (Var 0)) (PImp B next)))
        (checked_pinst m (Prim AddWrap w s [Var 0; Lit w s 1%Z]) 0 shifted)
  | None => None end.

(* The guard the traversal compares with is the one natural_guard builds. *)
Theorem construct_natural_guard_at : forall i, construct_natural_guard (Var i) = nat_guard_at i.
Proof. reflexivity. Qed.
Theorem construct_motive_exact : forall m w s Q,
  construct_motive m w s Q = checked_motive m (TInt w s) Q.
Proof.
  intros m w s Q. unfold construct_motive, checked_motive.
  destruct s; cbn [negb]; rewrite ?andb_true_r, ?andb_false_r; reflexivity.
Qed.
(* On every binder that has a motive, the two builders are the case builders
   the checker's induction rule is modeled with. *)
Theorem construct_cases_exact : forall m w s Q B, construct_motive m w s Q = Some B ->
  forall P, construct_base m w s P = checked_motive_base m (TInt w s) P /\
            construct_step m w s P = checked_motive_step m (TInt w s) P.
Proof.
  intros m w s Q B E P. rewrite construct_motive_exact in E.
  apply checked_motive_cases in E as [[v [T [_ _]]]|[T _]]; inversion T; subst.
  - split; [reflexivity|].
    unfold construct_step, checked_motive_step, checked_ind_step, construct_range.
    rewrite andb_false_r. reflexivity.
  - split; [reflexivity|]. cbn [checked_motive_step].
    unfold construct_step, checked_natural_step.
    destruct (checked_pshift m 1 1 P) as [shifted|]; [|reflexivity].
    destruct (checked_pinst m _ 0 shifted); reflexivity.
Qed.

(* A function is admitted only together with the exact text of every function
   of this file it calls. *)
Definition premise_motive (guard strip src : list string) m w s Q : option prop :=
  if lines_eqb guard natural_guard_source && lines_eqb strip strip_natural_guard_source &&
     lines_eqb src induction_motive_source
  then construct_motive m w s Q else None.
Definition premise_base (src : list string) m w s P : option prop :=
  if lines_eqb src induction_base_source then construct_base m w s P else None.
Definition premise_step (guard src : list string) m w s P : option prop :=
  if lines_eqb guard natural_guard_source && lines_eqb src induction_step_source
  then construct_step m w s P else None.
Definition premise_exists (src : list string) m T B P : option prop :=
  if lines_eqb src existential_premise_source then
    lift1 (fun Q => PAll T (PImp B Q)) (checked_pshift m 1 0 P)
  else None.
Theorem premise_motive_refines : forall guard strip src m w s Q B,
  premise_motive guard strip src m w s Q = Some B ->
  guard = natural_guard_source /\ strip = strip_natural_guard_source /\ src = induction_motive_source /\
  ((s = false /\ int_ok w = true /\ B = Q) \/
   (TInt w s = TInt 0 true /\ strip_nat_guard 0 Q = Some B)).
Proof.
  intros guard strip src m w s Q B E. unfold premise_motive in E.
  destruct (lines_eqb guard natural_guard_source) eqn:G; [|discriminate].
  destruct (lines_eqb strip strip_natural_guard_source) eqn:S; [|discriminate].
  destruct (lines_eqb src induction_motive_source) eqn:M; [|discriminate]. cbn [andb] in E.
  split; [now apply lines_eqb_exact|]. split; [now apply lines_eqb_exact|]. split; [now apply lines_eqb_exact|].
  rewrite construct_motive_exact in E.
  apply checked_motive_cases in E as [[v [T [O ->]]]|[T E]].
  - left. inversion T; subst. auto.
  - right. split; [exact T|]. eapply checked_strip_nat_guard_refines; exact E.
Qed.
Theorem premise_base_refines : forall src m w s P R,
  premise_base src m w s P = Some R -> src = induction_base_source /\ R = pinst (Lit w s 0%Z) 0 P.
Proof.
  intros src m w s P R E. unfold premise_base in E.
  destruct (lines_eqb src induction_base_source) eqn:S; [|discriminate].
  split; [now apply lines_eqb_exact|]. unfold construct_base in E. eapply checked_pinst_refines; exact E.
Qed.
Theorem premise_step_refines : forall guard src m w s P R,
  premise_step guard src m w s P = Some R ->
  guard = natural_guard_source /\ src = induction_step_source /\
  R = PAll (TInt w s) (PImp (construct_range w s (Var 0))
    (PImp P (pinst (Prim AddWrap w s [Var 0; Lit w s 1%Z]) 0 (pshift 1 1 P)))).
Proof.
  intros guard src m w s P R E. unfold premise_step in E.
  destruct (lines_eqb guard natural_guard_source) eqn:G; [|discriminate].
  destruct (lines_eqb src induction_step_source) eqn:S; [|discriminate]. cbn [andb] in E.
  split; [now apply lines_eqb_exact|]. split; [now apply lines_eqb_exact|].
  unfold construct_step in E.
  destruct (checked_pshift m 1 1 P) as [shifted|] eqn:H; [|discriminate].
  apply checked_pshift_refines in H. subst shifted.
  destruct (checked_pinst m (Prim AddWrap w s [Var 0; Lit w s 1%Z]) 0 (pshift 1 1 P)) as [next|] eqn:N;
    cbn [lift1] in E; [|discriminate].
  apply checked_pinst_refines in N. subst next. now inversion E.
Qed.
(* The premises at the two binders the rule admits, as Checker.v states them. *)
Corollary premise_unsigned_base_refines : forall src m w P R,
  premise_base src m w false P = Some R -> src = induction_base_source /\ R = ind_base w P.
Proof. exact (fun src m w => premise_base_refines src m w false). Qed.
Corollary premise_unsigned_step_refines : forall guard src m w P R,
  premise_step guard src m w false P = Some R -> src = induction_step_source /\ R = ind_step w P.
Proof.
  intros guard src m w P R E. apply premise_step_refines in E as [_ [S ->]].
  split; [exact S|]. unfold construct_range. now rewrite andb_false_r.
Qed.
Corollary premise_natural_base_refines : forall src m P R,
  premise_base src m 0 true P = Some R -> src = induction_base_source /\ R = nat_ind_base P.
Proof. exact (fun src m => premise_base_refines src m 0 true). Qed.
Corollary premise_natural_step_refines : forall guard src m P R,
  premise_step guard src m 0 true P = Some R -> src = induction_step_source /\ R = nat_ind_step P.
Proof. intros guard src m P R E. apply premise_step_refines in E as [_ [S ->]]. split; [exact S|reflexivity]. Qed.
Theorem premise_exists_refines : forall src m T B P R,
  premise_exists src m T B P = Some R -> src = existential_premise_source /\ R = PAll T (PImp B (pshift 1 0 P)).
Proof.
  intros src m T B P R E. unfold premise_exists in E.
  destruct (lines_eqb src existential_premise_source) eqn:S; [|discriminate].
  split; [now apply lines_eqb_exact|].
  destruct (checked_pshift m 1 0 P) as [Q|] eqn:Qeq; cbn [lift1] in E; [|discriminate].
  apply checked_pshift_refines in Qeq. inversion E; subst. reflexivity.
Qed.
