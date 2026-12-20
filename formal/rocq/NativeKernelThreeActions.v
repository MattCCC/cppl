From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations.
From CppL Require Import NativeKernelMaskedOperand.
From CppL Require Import NativeKernelTwoEvaluations NativeKernelSpendingTrials.
From CppL Require Import NativeKernelSpendingOrders.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* One inert name and two actions. Either action may change the state,
   provided the resulting square commutes at the depth being checked. *)
Definition inert_at d u x := forall s, act u d s = Some (Returned s x).

Definition commuting_at d v w s b c t p q :=
  act v d s = Some (Returned p b) /\ act w d p = Some (Returned t c) /\
  act w d s = Some (Returned q c) /\ act v d q = Some (Returned t b).

Theorem three_actions : forall A u v w order run, arranged A [u;v;w] order run ->
  forall d s a b c t p q, inert_at d u a -> commuting_at d v w s b c t p q ->
    forall k, run k d s = k [a;b;c] d t.
Proof.
  intros * Step d s a b c t p q Read (V & W & W0 & V0) k.
  remember [u;v;w] as args eqn:Eq in Step.
  destruct Step as [|l x r tail aux Next];[discriminate|].
  destruct l as [|i [|j [|h l]]].
  - cbn [app] in Eq,Next. injection Eq as -> ->.
    unfold chain at 1. rewrite Read. cbv beta iota zeta.
    lazymatch goal with |- aux ?k' _ _ = _ => destruct (two_runs _ _ _ _ _ Next k') as [E|E] end;
      rewrite E;unfold chain;[rewrite V,W|rewrite W0,V0];reflexivity.
  - cbn [app] in Eq,Next. injection Eq as -> -> ->.
    unfold chain at 1. rewrite V. cbv beta iota zeta.
    lazymatch goal with |- aux ?k' _ _ = _ => destruct (two_runs _ _ _ _ _ Next k') as [E|E] end;
      rewrite E;unfold chain;[rewrite Read,W|rewrite W,Read];reflexivity.
  - cbn [app] in Eq,Next. injection Eq as -> -> -> ->.
    unfold chain at 1. rewrite W0. cbv beta iota zeta.
    lazymatch goal with |- aux ?k' _ _ = _ => destruct (two_runs _ _ _ _ _ Next k') as [E|E] end;
      rewrite E;unfold chain;[rewrite Read,V0|rewrite V0,Read];reflexivity.
  - destruct l;discriminate.
Qed.

Theorem three_order_exits : forall A u v w order run, arranged A [u;v;w] order run ->
  forall s a b c t p q, (forall d, inert_at d u a) ->
    ends (act v) s (Returned p b) -> ends (act w) p (Returned t c) ->
    ends (act w) s (Returned q c) -> ends (act v) q (Returned t b) ->
    forall k o, ends (run k) s o <-> ends (k [a;b;c]) t o.
Proof.
  intros * Plan s a b c t p q Read [i V] [j W] [l W0] [m V0] k o.
  assert (Swap : forall d, i+j+l+m <= d -> run k d s = k [a;b;c] d t).
  { intros d H. exact (three_actions A u v w order run Plan d s a b c t p q (Read d)
      (conj (V d ltac:(lia)) (conj (W d ltac:(lia)) (conj (W0 d ltac:(lia)) (V0 d ltac:(lia))))) k). }
  split;intros [n End];exists (i+j+l+m+n);intros d Ge;
    [rewrite <- Swap by lia|rewrite Swap by lia];apply End;lia.
Qed.
