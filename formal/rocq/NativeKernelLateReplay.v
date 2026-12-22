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

Definition close_from {A} (s : state) (left right : exec A) :=
  exists h, forall d, h <= d -> left d s = right d s.

Lemma close_wp : forall A s (left right : exec A), close_from s left right ->
  forall Q X, wp left Q X s -> wp right Q X s.
Proof.
  intros * [h Same] Q X [o [[b End] Post]].
  exists o. split;[|exact Post]. exists (h+b). intros d Ge.
  rewrite <- (Same d ltac:(lia)). apply End;lia.
Qed.

Lemma close_exits : forall A s (left right : exec A), close_from s left right ->
  forall o, ends left s o <-> ends right s o.
Proof.
  intros * [h Same] o. split;intros [b Run];exists (b+h);intros d Ge.
  - rewrite <- (Same d ltac:(lia)). apply Run;lia.
  - rewrite (Same d ltac:(lia)). apply Run;lia.
Qed.

Theorem late_replay : forall A E u v (m : exec rv) s x,
  let s' := if free false [u;v] then NativeCxxOrderBridge.begun [u;v] s else s in
  ends (act u) s' (Returned s' x) -> close_from s' (act v) m ->
  @same_depth_orders A E [u;v] s ->
  forall order run, arranged A [u;replay_operand v m] order run ->
  forall k, exists h, forall d, h <= d -> operands E false [u;v] k d s = run k d s'.
Proof.
  intros A E u v m s x s' [i Left] [j Equiv] [h Same] order run Plan k. unfold s' in *.
  exists (i+j+h). intros d D. specialize (Left d ltac:(lia)).
  specialize (Equiv d ltac:(lia)). specialize (Same d ltac:(lia)).
  destruct (two_runs A u (replay_operand v m) order run Plan k) as [L|R].
  - rewrite (Same _ _ (source_order A [u;v]) k),L.
    cbn [in_turn replay_operand act]. unfold chain. now rewrite Left,Equiv.
  - rewrite (Same _ _ (choose_argument A [u] v [] [u] _ (source_order A [u])) k),R.
    cbn [in_turn replay_operand act]. unfold chain. now rewrite Equiv.
Qed.
