From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations.
From CppL Require Import NativeKernelMaskedOperand.
From CppL Require Import NativeKernelTwoEvaluations NativeKernelSpendingTrials.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Both the watched and the uninstrumented runs are compared at the
   same interpreter depth. There is no need to posit callee success. *)
Definition spending_reads u v name s a N x :=
  kind u = Action /\ kind v = Action /\ spent u = [] /\ spent v = [name] /\
  reads_now name s (RLoc a) /\ without [a] (memory s) = Some N /\
  reads_now (act u) (State N (next s)) x /\ readable N x = true /\ reads_now (act u) s x.

Definition spending_post u name a N x t :=
  reads_now name t (RLoc a) /\ without [a] (memory t) = Some N /\ reads_now (act u) t x.

Theorem spending_agreement : forall A E u v name s a N x Q X,
  spending_reads u v name s a N x ->
  wp (act v) Q X s -> (forall t y, Q t y -> spending_post u name a N x t) ->
  exists h, forall d, h <= d -> forall order run, arranged A [u;v] order run ->
    forall k, operands E false [u;v] k d s = run k d s.
Proof.
  intros * (U & V & Empty & Spent & Addr & Mask & Trial & Whole & Read)
    [[t y|t e| |] [[h Done] Post]] Keep;try contradiction.
  - destruct (Keep _ _ Post) as [Name [After Last]].
    exists h. intros d Ge order run Plan k. specialize (Done d Ge).
    rewrite (spending_return A E u v name s a N x U V Empty Spent Addr Mask Trial Whole Read
      d t y Done Name After k).
    destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];unfold chain;
      [rewrite Read,Done|rewrite Done,Last];reflexivity.
  - exists h. intros d Ge order run Plan k. specialize (Done d Ge).
    rewrite (spending_failure A E u v name s a N x U V Empty Spent Addr Mask Trial Whole Read
      d t e Done k).
    destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];unfold chain;
      [rewrite Read,Done|rewrite Done];reflexivity.
Qed.

(* Every order agrees with the machine, from the state the group begins
   its operands in. *)
Definition same_depth_orders {A} E us s :=
  exists h, forall d, h <= d -> forall order run, arranged A us order run ->
    forall k, operands E false us k d s =
      run k d (if free false us then NativeCxxOrderBridge.begun us s else s).

Lemma same_depth_exits : forall A E us s, @same_depth_orders A E us s ->
  forall order run, arranged A us order run -> forall k o,
    ends (operands E false us k) s o <->
    ends (run k) (if free false us then NativeCxxOrderBridge.begun us s else s) o.
Proof.
  intros * [h All] order run Plan k o. split;intros [m Run];exists (h+m);intros d Ge.
  - rewrite <- (All d ltac:(lia) order run Plan k). apply Run;lia.
  - rewrite (All d ltac:(lia) order run Plan k). apply Run;lia.
Qed.

Theorem same_depth_posts : forall A E us s, @same_depth_orders A E us s ->
  let s' := if free false us then NativeCxxOrderBridge.begun us s else s in
  forall k Q X, wp (in_turn false us k) Q X s' ->
  wp (operands E false us k) Q X s /\
  forall order run, arranged A us order run -> wp (run k) Q X s'.
Proof.
  intros * Same s' k Q X [o [Run Post]].
  pose proof (proj2 (same_depth_exits A E us s Same _ _ (source_order A us) k o) Run) as Src.
  split;[now exists o|]. intros order run Plan. exists o.
  split;[exact (proj1 (same_depth_exits _ _ _ _ Same _ _ Plan k o) Src)|exact Post].
Qed.
