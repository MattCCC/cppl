From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations.
From CppL Require Import NativeKernelMaskedOperand.
From CppL Require Import NativeKernelTwoEvaluations NativeKernelSpendingTrials.
From CppL Require Import NativeKernelMaskedExact NativeKernelSpendingOrders.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* A member name followed by an action. Unlike two actions this pair has
   no isolated trial when both lists of move sources are empty. *)
Lemma member_source : forall A E u v,
  kind u = Name -> spent u = [] -> kind v = Action -> spent v = [] ->
  forall (k : list rv -> exec A) d s, operands E false [u;v] k d s = in_turn false [u;v] k d s.
Proof.
  intros * L X R Y k d s.
  assert (Facts : interfere [u;v] = true /\ trials false [u;v] = [] /\ all_spent [u;v] = []).
  { unfold interfere,trials. cbn [concerned changing trials_after all_spent].
    rewrite L,X,R,Y. repeat split. }
  destruct Facts as [Inter [Tests NoneSpent]].
  unfold operands,among. rewrite Inter,Tests,NoneSpent.
  unfold tried. destruct (turn E (next s));reflexivity.
Qed.

Theorem member_orders : forall A E u v s x Q X,
  kind u = Name -> spent u = [] -> kind v = Action -> spent v = [] ->
  ends (act u) s (Returned s x) -> wp (act v) Q X s ->
  (forall t y, Q t y -> ends (act u) t (Returned t x)) ->
  @same_depth_orders A E [u;v] s.
Proof.
  intros * L P R S [i Read] [[t y|t e| |] [[j End] Post]] Stable;try contradiction.
  - destruct (Stable t y Post) as [b After]. exists (i+j+b).
    intros d D order run Plan k. rewrite (member_source A E u v L P R S).
    specialize (Read d ltac:(lia)). specialize (End d ltac:(lia)). specialize (After d ltac:(lia)).
    destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];cbn [in_turn];unfold chain;
      now rewrite ?Read,?End,?After.
  - exists (i+j). intros d D order run Plan k. rewrite (member_source A E u v L P R S).
    specialize (Read d ltac:(lia)). specialize (End d ltac:(lia)).
    destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];cbn [in_turn];unfold chain;
      now rewrite ?Read,?End.
Qed.
