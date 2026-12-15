(* Compositional termination for the same statement evaluator. A completed
   result may be a return, an exception, termination or undefined behavior;
   combine these theorems with path-sensitive safety to obtain total
   correctness. A fuel limit alone never establishes termination. *)
From Stdlib Require Import List Bool Arith Lia Arith.Wf_nat.
From CppL Require Import NativeExecution NativeStatementExecution NativeStatementSimulation NativeStatementObligations.
Import ListNotations.
Module StatementTermination.
Section Termination.
Context {S A Op Test Expr : Type}.
Variables (action : Op -> computation S unit) (test : Test -> computation S bool)
  (expression : Expr -> computation S A).
Local Abbreviation stmt := (statement Op Test Expr).
Local Abbreviation result := (outcome S (control A)).
Local Abbreviation eval := (execute_statement action test expression).
Definition finishes (p : stmt) (s : S) (r : result) := finite_statement_execution action test expression p s r.
Definition terminates (P : S -> Prop) (p : stmt) := forall s, P s -> exists r, finishes p s r.
Lemma common_fuel : forall p q s t r o,
  finishes p s r -> finishes q t o -> exists fuel, eval fuel p s = Some r /\ eval fuel q t = Some o.
Proof.
  intros p q s t r o [f F] [g G]. exists (Nat.max f g). split.
  - eapply execute_statement_fuel_monotone; [apply Nat.le_max_l|exact F].
  - eapply execute_statement_fuel_monotone; [apply Nat.le_max_r|exact G].
Qed.
Lemma finite_sequence_next : forall p q s t o,
  finishes p s (Returned t FallThrough) -> finishes q t o -> finishes (StSequence p q) s o.
Proof.
  intros p q s t o P Q. destruct (common_fuel _ _ _ _ _ _ P Q) as [fuel [F G]].
  exists (Datatypes.S fuel). cbn [execute_statement]. rewrite F. exact G.
Qed.
Lemma finite_sequence_escape : forall p q s o,
  finishes p s o -> (forall t, o <> Returned t FallThrough) -> finishes (StSequence p q) s o.
Proof.
  intros p q s o [fuel E] Escape. exists (Datatypes.S fuel). cbn [execute_statement]. rewrite E.
  destruct o as [t c|t ex| |]; try reflexivity. destruct c; try reflexivity.
  exfalso. apply (Escape t). reflexivity.
Qed.
Theorem sequence_terminates : forall (P R : S -> Prop) p q,
  terminates P p -> (forall s t, P s -> finishes p s (Returned t FallThrough) -> R t) ->
  terminates R q -> terminates P (StSequence p q).
Proof.
  intros P R p q TP Post TQ s Pre. destruct (TP s Pre) as [o F].
  destruct o as [t c|t ex| |].
  - destruct c as [|v| |].
    + destruct (TQ t (Post s t Pre F)) as [r G]. exists r. eapply finite_sequence_next; eauto.
    + eexists. eapply finite_sequence_escape; [exact F|intros u H; discriminate].
    + eexists. eapply finite_sequence_escape; [exact F|intros u H; discriminate].
    + eexists. eapply finite_sequence_escape; [exact F|intros u H; discriminate].
  - eexists. eapply finite_sequence_escape; [exact F|intros u H; discriminate].
  - eexists. eapply finite_sequence_escape; [exact F|intros u H; discriminate].
  - eexists. eapply finite_sequence_escape; [exact F|intros u H; discriminate].
Qed.
Theorem branch_terminates : forall (P Y N : S -> Prop) cond p q,
  (forall s t, P s -> test cond s = Returned t true -> Y t) ->
  (forall s t, P s -> test cond s = Returned t false -> N t) ->
  terminates Y p -> terminates N q -> terminates P (StIf cond p q).
Proof.
  intros P Y N cond p q Yes No PY QN s Pre.
  destruct (test cond s) as [t [|]|t ex| |] eqn:C.
  - destruct (PY t (Yes s t Pre C)) as [o [fuel E]]. exists o, (Datatypes.S fuel).
    cbn [execute_statement]. now rewrite C.
  - destruct (QN t (No s t Pre C)) as [o [fuel E]]. exists o, (Datatypes.S fuel).
    cbn [execute_statement]. now rewrite C.
  - exists (Raised t ex), 1. cbn [execute_statement]. now rewrite C.
  - exists Undefined, 1. cbn [execute_statement]. now rewrite C.
  - exists Terminated, 1. cbn [execute_statement]. now rewrite C.
Qed.
Lemma finite_while_continue : forall cond body s t u c o,
  test cond s = Returned t true -> finishes body t (Returned u c) ->
  (c = FallThrough \/ c = ContinueLoop) -> finishes (StWhile cond body) u o ->
  finishes (StWhile cond body) s o.
Proof.
  intros cond body s t u c o C B Continue Loop.
  destruct (common_fuel _ _ _ _ _ _ B Loop) as [fuel [F G]].
  exists (Datatypes.S fuel). cbn [execute_statement]. rewrite C. cbn [branch_statement]. rewrite F.
  destruct Continue as [-> | ->]; exact G.
Qed.
Lemma finite_while_exit : forall cond body s t r,
  test cond s = Returned t true -> finishes body t r ->
  (forall u, r <> Returned u FallThrough /\ r <> Returned u ContinueLoop) ->
  finishes (StWhile cond body) s (match r with Returned u BreakLoop => Returned u FallThrough | _ => r end).
Proof.
  intros cond body s t r C [fuel B] Exit. exists (Datatypes.S fuel).
  cbn [execute_statement]. rewrite C. cbn [branch_statement]. rewrite B.
  destruct r as [u c|u e| |]; try reflexivity. destruct c; try reflexivity.
  - exfalso. exact (proj1 (Exit u) eq_refl).
  - exfalso. exact (proj2 (Exit u) eq_refl).
Qed.
Theorem ranked_while_terminates : forall (Inv R : S -> Prop) (rank : S -> nat) cond body,
  (forall s t, Inv s -> test cond s = Returned t true -> R t) ->
  terminates R body ->
  (forall s t u c, Inv s -> test cond s = Returned t true ->
    finishes body t (Returned u c) -> (c = FallThrough \/ c = ContinueLoop) ->
    Inv u /\ rank u < rank s) ->
  terminates Inv (StWhile cond body).
Proof.
  intros Inv R rank cond body Entry Body Decrease s.
  remember (rank s) as n eqn:N. revert s N.
  induction n as [n IH] using lt_wf_ind; intros s N Pre.
  destruct (test cond s) as [t [|]|t ex| |] eqn:C.
  - destruct (Body t (Entry s t Pre C)) as [r B].
    assert (Continue : forall u c, r = Returned u c -> (c = FallThrough \/ c = ContinueLoop) ->
      exists o, finishes (StWhile cond body) s o).
    { intros u c Eq Kind. rewrite Eq in B.
      destruct (Decrease s t u c Pre C B Kind) as [InvU Dec].
      assert (D : rank u < n) by lia.
      destruct (IH (rank u) D u eq_refl InvU) as [o O]. exists o.
      eapply finite_while_continue; eauto. }
    destruct r as [u c|u e| |].
    + destruct c as [|v| |].
      * eapply Continue; [reflexivity|now left].
      * exists (Returned u (ReturnValue v)). apply (finite_while_exit cond body s t (Returned u (ReturnValue v)) C B).
        intros x. split; discriminate.
      * exists (Returned u FallThrough). apply (finite_while_exit cond body s t (Returned u BreakLoop) C B).
        intros x. split; discriminate.
      * eapply Continue; [reflexivity|now right].
    + exists (Raised u e). apply (finite_while_exit cond body s t (Raised u e) C B). intros x; split; discriminate.
    + exists Undefined. apply (finite_while_exit cond body s t Undefined C B). intros x; split; discriminate.
    + exists Terminated. apply (finite_while_exit cond body s t Terminated C B). intros x; split; discriminate.
  - exists (Returned t FallThrough), 1. cbn [execute_statement]. now rewrite C.
  - exists (Raised t ex), 1. cbn [execute_statement]. now rewrite C.
  - exists Undefined, 1. cbn [execute_statement]. now rewrite C.
  - exists Terminated, 1. cbn [execute_statement]. now rewrite C.
Qed.
Theorem scope_terminates : forall P p cleanup,
  terminates P p -> terminates P (StScope p cleanup).
Proof.
  intros P p cleanup T s Pre. destruct (T s Pre) as [r [fuel E]].
  exists (close_scope (action cleanup) r), (Datatypes.S fuel).
  cbn [execute_statement]. rewrite E. destruct r; reflexivity.
Qed.
Theorem noexcept_terminates : forall P p,
  terminates P p -> terminates P (StNoexcept p).
Proof.
  intros P p T s Pre. destruct (T s Pre) as [r [fuel E]].
  exists (close_noexcept r), (Datatypes.S fuel). cbn [execute_statement]. rewrite E. destruct r; reflexivity.
Qed.
Theorem catch_terminates : forall (P H : S -> Prop) p ex handler,
  terminates P p -> (forall s t, P s -> finishes p s (Raised t ex) -> H t) ->
  terminates H handler -> terminates P (StCatch p ex handler).
Proof.
  intros P H p ex handler T Post TH s Pre. destruct (T s Pre) as [r [fuel E]].
  destruct r as [t c|t e| |].
  - exists (Returned t c), (Datatypes.S fuel). cbn [execute_statement]. now rewrite E.
  - destruct (exception_kind_eq_dec e ex) as [Eq|Ne].
    + subst e. assert (F : finishes p s (Raised t ex)) by (exists fuel; exact E).
      destruct (TH t (Post s t Pre F)) as [o G].
      destruct (common_fuel _ _ _ _ _ _ F G) as [k [First Last]].
      exists o, (Datatypes.S k). cbn [execute_statement]. rewrite First. unfold catch_statement.
      destruct (exception_kind_eq_dec ex ex); [exact Last|contradiction].
    + exists (Raised t e), (Datatypes.S fuel). cbn [execute_statement]. rewrite E. unfold catch_statement.
      destruct (exception_kind_eq_dec e ex); [contradiction|reflexivity].
  - exists Undefined, (Datatypes.S fuel). cbn [execute_statement]. now rewrite E.
  - exists Terminated, (Datatypes.S fuel). cbn [execute_statement]. now rewrite E.
Qed.
Theorem total_correctness : forall P p Q s,
  terminates P p -> StatementObligations.verifies action test expression P p Q -> P s ->
  exists r, finishes p s r /\ Q r.
Proof.
  intros P p Q s T V Pre. destruct (T s Pre) as [r Run]. exists r. split; [exact Run|].
  eapply StatementObligations.completed_postcondition; eauto.
Qed.
End Termination.
End StatementTermination.
