From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations.
From CppL Require Import NativeKernelMaskedOperand.
From CppL Require Import NativeKernelTwoEvaluations NativeKernelSpendingTrials.
From CppL Require Import NativeKernelSpendingOrders.
From CppL Require Import NativeKernelManyMoves.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition changes_reads u v m ms s ps N x :=
  kind u = Action /\ kind v = Action /\ spent u = [] /\ spent v = m::ms /\
  addresses_now (m::ms) s ps /\ without ps (memory s) = Some N /\
  reads_now (act u) (State N (next s)) x /\ readable N x = true /\ reads_now (act u) s x.

Definition changes_post u v ps N x t :=
  addresses_now (spent v) t ps /\ without ps (memory t) = Some N /\ reads_now (act u) t x.

Theorem changes_agreement : forall A E u v m ms s ps N x Q X,
  changes_reads u v m ms s ps N x ->
  wp (act v) Q X s -> (forall t y, Q t y -> changes_post u v ps N x t) ->
  @same_depth_orders A E [u;v] s.
Proof.
  intros * (U & V & Empty & Spent & Addr & Mask & Trial & Whole & Read)
    [[t y|t e| |] [[h Done] Post]] Keep;try contradiction;
    assert (Start : (if free false [u;v] then NativeCxxOrderBridge.begun [u;v] s else s) = s)
      by (unfold free;cbn [all_spent];rewrite Empty,Spent;reflexivity).
  - destruct (Keep _ _ Post) as [Name [After Last]].
    exists h. intros d Ge order run Plan k. specialize (Done d Ge). rewrite Start.
    rewrite (changes_return A E u v m ms s ps N x U V Empty Spent Addr Mask Trial Whole Read
      d t y Done Name After k).
    destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];unfold chain;
      [rewrite Read,Done|rewrite Done,Last];reflexivity.
  - exists h. intros d Ge order run Plan k. specialize (Done d Ge). rewrite Start.
    rewrite (changes_failure A E u v m ms s ps N x U V Empty Spent Addr Mask Trial Whole Read
      d t e Done k).
    destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];unfold chain;
      [rewrite Read,Done|rewrite Done];reflexivity.
Qed.

Theorem changes_success : forall A E u v m ms s ps N x d t y,
  changes_reads u v m ms s ps N x ->
  act v d s = Some (Returned t y) -> changes_post u v ps N x t ->
  forall order run, arranged A [u;v] order run ->
    forall k, operands E false [u;v] k d s = k [x;y] d t /\ run k d s = k [x;y] d t.
Proof.
  intros * (U & V & Empty & Spent & Addr & Mask & Trial & Whole & Read)
    Done (Name & After & Last) order run Plan k.
  split.
  - exact (changes_return A E u v m ms s ps N x U V Empty Spent Addr Mask Trial Whole Read
      d t y Done Name After k).
  - destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];unfold chain;
      [rewrite Read,Done|rewrite Done,Last];reflexivity.
Qed.

Theorem changes_raised : forall A E u v m ms s ps N x d t e,
  changes_reads u v m ms s ps N x ->
  act v d s = Some (Raised t e) ->
  forall order run, arranged A [u;v] order run ->
    forall k, operands E false [u;v] k d s = Some (Raised t e) /\ run k d s = Some (Raised t e).
Proof.
  intros * (U & V & Empty & Spent & Addr & Mask & Trial & Whole & Read)
    Done order run Plan k.
  split.
  - exact (changes_failure A E u v m ms s ps N x U V Empty Spent Addr Mask Trial Whole Read
      d t e Done k).
  - destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];unfold chain;
      [rewrite Read,Done|rewrite Done];reflexivity.
Qed.
