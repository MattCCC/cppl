(* Finite syntax admission and per-operation validation for the existing
   statement machine. Includes destructor leaves in continuation frames.
   The comparison of leaf computations is universal over states; no test
   corpus, source name, or supplied trace is used as a semantic witness. *)
From Stdlib Require Import List Bool.
From CppL Require Import NativeExecution NativeStatementExecution NativeStatementSimulation.
From CppL Require Import NativeStatementLowering.
Import ListNotations.
Module LeafCoverageRefinement.
Section Coverage.
Context {O T X : Type}.
Variables (op_ok : O -> bool) (test_ok : T -> bool) (expr_ok : X -> bool).
Fixpoint covered (p : statement O T X) : bool :=
  match p with
  | StAction a => op_ok a
  | StReturn x => expr_ok x
  | StSequence p q | StCatch p _ q => covered p && covered q
  | StIf t p q => test_ok t && covered p && covered q
  | StWhile t p => test_ok t && covered p
  | StScope p a => covered p && op_ok a
  | StNoexcept p => covered p
  | _ => true
  end.
Definition covered_frame (f : continuation O T X) : bool :=
  match f with
  | KSequence p | KHandler _ p => covered p
  | KLoop t p => test_ok t && covered p
  | KCleanup a => op_ok a
  | KNoexcept => true
  end.
Definition covered_config {S A} (c : configuration S A O T X) : bool :=
  match c with
  | Running p _ k => covered p && forallb covered_frame k
  | Yielding _ k => forallb covered_frame k
  | Halted _ => true
  end.
Context {S A : Type}.
Variables (a a' : O -> computation S unit) (t t' : T -> computation S bool)
  (x x' : X -> computation S A).
Local Abbreviation step := (machine_step a t x).
Local Abbreviation step' := (machine_step a' t' x').
Local Ltac split_guards := repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H as [? ?]
  end.
Theorem covered_step_preserved : forall c d,
  covered_config c = true -> step c = Some d -> covered_config d = true.
Proof.
  intros [p s k|r k|r] d C D.
  - destruct p as [|o|e| | |p q|b p q|b p|ex|p ex q|p o|p];
      cbn [machine_step covered_config covered covered_frame forallb] in *;
      split_guards;
      try solve [inversion D; subst d; cbn [covered_config covered_frame forallb covered];
           repeat rewrite andb_true_iff; auto].
    + destruct (t b s) as [s' []|s' ex| |]; inversion D; subst d;
        cbn [covered_config covered_frame forallb covered]; repeat rewrite andb_true_iff; auto.
    + destruct (t b s) as [s' []|s' ex| |]; inversion D; subst d;
        cbn [covered_config covered_frame forallb covered]; repeat rewrite andb_true_iff; auto.
  - destruct k as [|f k]; [inversion D; reflexivity|].
    destruct f as [p|b p|ex p|o|];
      cbn [machine_step covered_config covered_frame covered forallb] in *; split_guards.
    + destruct r as [s []|s e| |]; inversion D; subst d;
        cbn [covered_config covered_frame forallb covered]; repeat rewrite andb_true_iff; auto.
    + destruct r as [s []|s e| |]; inversion D; subst d;
        cbn [covered_config covered_frame forallb covered]; repeat rewrite andb_true_iff; auto.
    + destruct r as [s v|s e| |]; try solve [inversion D; subst d; assumption].
      destruct (exception_kind_eq_dec e ex); inversion D; subst d;
        cbn [covered_config covered_frame forallb covered]; repeat rewrite andb_true_iff; auto.
    + inversion D; subst d. assumption.
    + inversion D; subst d. assumption.
  - discriminate.
Qed.
Hypothesis actions_exact : forall o, op_ok o = true -> forall s, a o s = a' o s.
Hypothesis tests_exact : forall b, test_ok b = true -> forall s, t b s = t' b s.
Hypothesis expressions_exact : forall e, expr_ok e = true -> forall s, x e s = x' e s.
Theorem checked_leaves_step : forall c,
  covered_config c = true -> step c = step' c.
Proof.
  intros [p s k|r k|r] C.
  - destruct p as [|o|e| | |p q|b p q|b p|ex|p ex q|p o|p];
      cbn [machine_step covered_config covered] in *; split_guards; try reflexivity.
    + now rewrite actions_exact by assumption.
    + now rewrite expressions_exact by assumption.
    + now rewrite tests_exact by assumption.
    + now rewrite tests_exact by assumption.
  - destruct k as [|f k]; [reflexivity|].
    destruct f as [p|b p|ex p|o|]; cbn [machine_step covered_config covered_frame forallb] in *;
      split_guards; try reflexivity.
    destruct r as [s v|s e| |]; cbn [close_scope]; unfold scoped;
      try reflexivity; now rewrite actions_exact by assumption.
  - reflexivity.
Qed.
Theorem checked_leaves_trace : forall c d,
  reaches step c d -> covered_config c = true ->
  reaches step' c d /\ covered_config d = true.
Proof.
  intros c d R. induction R as [c|c d e S0 R IH]; intro C.
  - split; [constructor|exact C].
  - assert (D : covered_config d = true) by (eapply covered_step_preserved; eauto).
    destruct (IH D) as [Run End]. split; [|exact End].
    econstructor; [rewrite <- checked_leaves_step by exact C; exact S0|exact Run].
Qed.
Theorem checked_leaves_terminal : forall p s r,
  covered p = true -> reaches step (Running p s []) (Halted r) ->
  reaches step' (Running p s []) (Halted r).
Proof.
  intros p s r P Run. eapply checked_leaves_trace in Run.
  - exact (proj1 Run).
  - cbn [covered_config forallb]. now rewrite P.
Qed.
End Coverage.
End LeafCoverageRefinement.
