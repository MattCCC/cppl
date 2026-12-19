(* SPEC: PROP-002 EQ-007 DEP-007 INDUCT-001 INDUCT-003 INDUCT-004
   CONTRACT-001 CONTRACT-002 LOOP-002 VERIFIED-008 JUDGMENT-007.
   Boundary cases computed or proved against the judgment definitions. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Typing Checker Certificate Linear ProofJudgments Hoare.
Import ListNotations.
Local Open Scope nat_scope.

Section ProofExamples.
Variable C : context.
Local Abbreviation word := (TInt 8 false).
Local Abbreviation same := (PEq word (Var 0) (Var 0)).

Example dependent_witness :
  kernel_check C (PAll word (PImp same (PEx word same)))
    (EAllI certificate word (EImpI certificate same
      (EExI certificate word (Var 0) same (EHyp certificate 0)))) = true.
Proof. exact (recheck C _ (pack_member C word same eq_refl eq_refl)). Qed.

(* The parameter is now one binder farther out. Substituting it for the
   witness cannot introduce a fresh fact about an unrelated constant. *)
Example wrong_witness :
  kernel_check C (PAll word (PImp same (PEx word (PEq word (Var 0) (Var 1)))))
    (EAllI certificate word (EImpI certificate same
      (EExI certificate word (Lit 8 false 0%Z) (PEq word (Var 0) (Var 1)) (EHyp certificate 0)))) = false.
Proof. reflexivity. Qed.

Example local_fact_cannot_escape : forall P,
  kernel_check C P (EHyp certificate 0) = false.
Proof. intros. unfold kernel_check, check. cbn [chk nth_error]. apply andb_false_r. Qed.

Example signed_induction_rejected : forall w B zero step,
  kernel_check C (PAll (TInt (S w) true) B)
    (EInd certificate (TInt (S w) true) zero step) = false.
Proof. intros. unfold kernel_check, check. cbn [chk]. now rewrite !andb_false_r. Qed.

Example missing_natural_guard : forall B zero step, strip_nat_guard 0 B = None ->
  kernel_check C (PAll (TInt 0 true) B) (EInd certificate (TInt 0 true) zero step) = false.
Proof. intros. unfold kernel_check, check. cbn [chk]. now rewrite H, !andb_false_r. Qed.
End ProofExamples.

(* A continue goes back to the invariant. A break skips both that check
   and the assignments following it in the loop body. *)
Definition countdown : @command nat nat :=
  Sequence
    (Loop (fun n => Some (negb (Nat.eqb n 0))) (fun _ => True)
      (Primitive (fun n => n <> 0) (fun n k t => k = Continue /\ t = Nat.pred n)))
    (finish (fun n => n)).
Example countdown_contract :
  triple (fun _ => True) countdown (exits (fun _ r t => r = 0 /\ t = 0) (fun _ _ => False)).
Proof.
  apply verified_triple. intros s _. split; [exact I |]. intros n _.
  destruct n as [|n].
  - split; [exact I |]. intros k t [-> ->]. split; [discriminate | split; reflexivity].
  - split; [discriminate |]. intros k t [-> ->]. split; [discriminate | exact I].
Qed.

Definition jump (k : @flow nat) (write : nat -> nat) : @command nat nat :=
  Primitive (fun _ => True) (fun s j t => j = k /\ t = write s).
Definition single_iteration (k : @flow nat) :=
  Loop (fun _ => Some true) (fun n => n = 0)
    (Sequence (jump k S) (assign (fun _ => 0))).

Example broken_invariant_on_continue :
  ~ requires (single_iteration Continue) (fun _ _ => True) 0.
Proof.
  intros [_ Head]. destruct (Head 0 eq_refl) as [_ Step].
  exact (Nat.neq_succ_0 0 (proj2 (Step Continue 1 (conj eq_refl eq_refl)))).
Qed.
Example break_keeps_post_write_state :
  requires (single_iteration Break) (fun k t => k = Next /\ t = 1) 0.
Proof.
  split; [reflexivity |]. intros n ->. split; [exact I |].
  intros k t [-> ->]. split; [discriminate | split; reflexivity].
Qed.

Example exception_bypasses_normal_return :
  triple (fun _ => True) (Sequence (jump Throw S) (finish (fun _ => 0)))
    (exits (fun _ _ _ => False) (fun s t => t = S s)).
Proof.
  apply verified_triple. intros s _. split; [exact I |].
  intros k t [-> ->]. split; [discriminate | reflexivity].
Qed.
Example cannot_call_outside_precondition : forall callee save Q,
  ~ requires (invoke (fun n => n <> 0) (callee : @command nat nat) save) Q 0.
Proof. intros callee save Q [Entry _]. exact (Entry eq_refl). Qed.
Example undefined_test_is_not_divergence : forall (a b : @command nat nat),
  ~ triple (fun _ => True) (Branch (fun _ => None) a b) (fun _ _ _ => True).
Proof.
  intros a b T. apply (proj1 (T 0 Fault 0 I (BadTest _ _ _ _ eq_refl))). reflexivity.
Qed.
