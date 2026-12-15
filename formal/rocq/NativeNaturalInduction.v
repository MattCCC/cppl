(* Checked construction of the guarded mathematical-natural induction cases.
   strip_natural_guard in kernel/src/proof.cpp follows a uint32 binder index,
   and its exhaustion is a refusal. Overflow in the substitutions that build
   the two cases is propagated rather than using an unchecked substitution. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Checker CheckedSubstitution Certificate.
Import ListNotations.
Local Open Scope nat_scope.

(* m is the exclusive index bound, 2^32 natively. No evidence term reaches
   this traversal: its only inputs are the goal's body and the index. *)
Fixpoint checked_strip_nat_guard (m i : nat) (Q : prop) : option prop :=
  match Q with
  | PAll T B => match checked_index_add m i 1 with
      | Some j => option_map (PAll T) (checked_strip_nat_guard m j B)
      | None => None end
  | PImp A B => if prop_eqb A (nat_guard_at i) then Some B
                else option_map (PImp A) (checked_strip_nat_guard m i B)
  | _ => None end.
Theorem checked_strip_nat_guard_refines : forall m Q i B,
  checked_strip_nat_guard m i Q = Some B -> strip_nat_guard i Q = Some B.
Proof.
  intros m Q. induction Q as [T a b|T Q IH|T Q IH|A IHA Q IH|A IHA Q IH|A IHA Q IH|];
    intros i B E; cbn [checked_strip_nat_guard strip_nat_guard] in *; try discriminate.
  - destruct (checked_index_add m i 1) as [j|] eqn:J; [|discriminate].
    apply checked_index_add_exact in J as [-> _]. rewrite Nat.add_1_r in E.
    destruct (checked_strip_nat_guard m (S i) Q) as [R|] eqn:X; [|discriminate].
    rewrite (IH _ _ X). exact E.
  - destruct (prop_eqb A (nat_guard_at i)); [exact E|].
    destruct (checked_strip_nat_guard m i Q) as [R|] eqn:X; [|discriminate].
    rewrite (IH _ _ X). exact E.
Qed.

(* The bound is the only difference: a goal whose leading binders fit the
   index is decided exactly as the structural rule decides it. *)
Fixpoint conclusion_binders (Q : prop) : nat :=
  match Q with PAll _ B => S (conclusion_binders B) | PImp _ B => conclusion_binders B | _ => 0 end.
Theorem checked_strip_nat_guard_in_range : forall m Q i,
  i + conclusion_binders Q < m -> checked_strip_nat_guard m i Q = strip_nat_guard i Q.
Proof.
  intros m Q. induction Q as [T a b|T Q IH|T Q IH|A IHA Q IH|A IHA Q IH|A IHA Q IH|];
    intros i B; cbn [checked_strip_nat_guard strip_nat_guard conclusion_binders] in *; try reflexivity.
  - unfold checked_index_add. rewrite (proj2 (Nat.ltb_lt (i + 1) m)) by lia.
    rewrite Nat.add_1_r, IH by lia. reflexivity.
  - now rewrite IH.
Qed.

Definition checked_natural_base m B := checked_pinst m (Lit 0 true 0%Z) 0 B.
Definition checked_natural_step m B : option prop :=
  match checked_pshift m 1 1 B with
  | Some shifted =>
      option_map (fun next => PAll (TInt 0 true) (PImp nat_guard (PImp B next)))
        (checked_pinst m (Prim AddWrap 0 true [Var 0; Lit 0 true 1%Z]) 0 shifted)
  | None => None end.
Definition checked_natural_cases m Q : option (prop * prop) :=
  match checked_strip_nat_guard m 0 Q with
  | Some B => match checked_natural_base m B, checked_natural_step m B with
      | Some base, Some step => Some (base, step) | _, _ => None end
  | None => None end.
Theorem checked_natural_base_exact : forall m B base,
  checked_natural_base m B = Some base -> base = nat_ind_base B.
Proof. intros. unfold checked_natural_base, nat_ind_base in *. eapply checked_pinst_refines; eauto. Qed.
Theorem checked_natural_step_exact : forall m B step,
  checked_natural_step m B = Some step -> step = nat_ind_step B.
Proof.
  intros m B step H. unfold checked_natural_step in H.
  destruct (checked_pshift m 1 1 B) as [shifted|] eqn:S; [|discriminate].
  apply checked_pshift_refines in S. subst shifted.
  destruct (checked_pinst m (Prim AddWrap 0 true [Var 0; Lit 0 true 1%Z]) 0 (pshift 1 1 B))
    as [next|] eqn:N; [|discriminate].
  apply checked_pinst_refines in N. subst next. inversion H. reflexivity.
Qed.
Theorem checked_natural_cases_exact : forall m Q base step,
  checked_natural_cases m Q = Some (base, step) ->
  exists B, strip_nat_guard 0 Q = Some B /\ base = nat_ind_base B /\ step = nat_ind_step B.
Proof.
  intros m Q base step H. unfold checked_natural_cases in H.
  destruct (checked_strip_nat_guard m 0 Q) as [B|] eqn:G; [|discriminate].
  apply checked_strip_nat_guard_refines in G.
  destruct (checked_natural_base m B) as [b|] eqn:X; [|discriminate].
  destruct (checked_natural_step m B) as [s|] eqn:Y; [|discriminate].
  inversion H; subst. exists B. split; [exact G|]. split.
  - eapply checked_natural_base_exact; eauto.
  - eapply checked_natural_step_exact; eauto.
Qed.
Theorem missing_natural_guard_refused : forall m Q,
  strip_nat_guard 0 Q = None -> checked_natural_cases m Q = None.
Proof.
  intros m Q N. unfold checked_natural_cases.
  destruct (checked_strip_nat_guard m 0 Q) as [B|] eqn:G; [|reflexivity].
  apply checked_strip_nat_guard_refines in G. congruence.
Qed.

(* The adapter consumes successful local case construction and recursive
   checker results. It introduces no additional induction principle. *)
Section Cases.
Variable sig : nat -> option (list ty * ty).
Variable normal : term -> term.
Variable arithmetic_accept : list ty -> list prop -> prop -> Certificate.certificate -> bool.
Theorem natural_case_check_refines : forall m G H Q base step e1 e2,
  checked_natural_cases m Q = Some (base, step) ->
  chk sig normal Certificate.certificate arithmetic_accept G H base e1 = true ->
  chk sig normal Certificate.certificate arithmetic_accept G H step e2 = true ->
  chk sig normal Certificate.certificate arithmetic_accept G H
    (PAll (TInt 0 true) Q) (EInd Certificate.certificate (TInt 0 true) e1 e2) = true.
Proof.
  intros m G H Q base step e1 e2 C B S.
  apply checked_natural_cases_exact in C as [body [Guard [-> ->]]].
  cbn [chk]. rewrite Guard, B, S. reflexivity.
Qed.
End Cases.
