From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxMoveOrder NativeCxxHeapLogic.
From CppL Require Import NativeKernelMaskedOperand.
From CppL Require Import NativeKernelTwoEvaluations NativeKernelSpendingTrials.
From CppL Require Import NativeKernelSpendingOrders.
From CppL Require Import NativeKernelManyMoves.
From CppL Require Import NativeKernelManyOrders.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition avoids_root p ps := Forall (fun q => root p <> root q) ps.

Lemma without_other_lookup : forall ps M N p, avoids_root p ps ->
  without ps M = Some N -> lookup (root p) N = lookup (root p) M.
Proof.
  induction ps as [|a ps IH];intros M N p Away Mask.
  - cbn [without] in Mask. now injection Mask as ->.
  - inversion Away as [|q qs Other Rest];subst.
    cbn [without] in Mask. destruct (assign false M a VMoved) as [L|] eqn:SetAt;[|discriminate].
    rewrite (IH L N p Rest Mask). exact (assign_other M a VMoved L (root p) SetAt Other).
Qed.

Lemma without_other_fetch : forall ps M N p, avoids_root p ps ->
  without ps M = Some N -> fetch N p = fetch M p.
Proof. intros * Other Mask. unfold fetch. now rewrite (without_other_lookup ps M N p Other Mask). Qed.

Theorem watched_effect : forall u ps, (forall t, addresses_now (spent u) t ps) ->
  forall d s t r, watched u d s = Some (Returned t r) ->
    act u d s = Some (Returned t r) /\
    exists N, without ps (memory s) = Some N /\ without ps (memory t) = Some N.
Proof.
  intros * Names d s t r Run.
  unfold watched,chain,store_now in Run.
  destruct (act u d s) as [[m a| | |]|] eqn:Step;try discriminate.
  rewrite (Names m d) in Run. unfold steady in Run.
  destruct (without ps (memory s)) as [N|] eqn:Before;try discriminate.
  destruct (without ps (memory m)) as [L|] eqn:After;try discriminate.
  destruct (heap_same L N) eqn:Eq;[|discriminate].
  apply heap_same_iff in Eq. subst L.
  injection Run as <- <-. split;[reflexivity|]. exists N. now split.
Qed.

Lemma watched_other : forall u ps p,
  (forall t, addresses_now (spent u) t ps) -> avoids_root p ps ->
  forall d s t r, watched u d s = Some (Returned t r) ->
    act u d s = Some (Returned t r) /\ fetch (memory t) p = fetch (memory s) p.
Proof.
  intros * Names Other d s t r Run.
  destruct (watched_effect u ps Names d s t r Run) as [Step [N [Before After]]].
  split;[exact Step|].
  rewrite <- (without_other_fetch ps _ N p Other Before).
  exact (eq_sym (without_other_fetch ps _ N p Other After)).
Qed.

Definition reads_from u p v x := forall s,
  fetch (memory s) p = Some v -> reads_now (act u) s x.

Theorem observed_pair : forall A E u v m ms ps p a x,
  kind u = Action -> kind v = Action -> spent u = [] -> spent v = m::ms ->
  (forall t, addresses_now (spent v) t ps) -> avoids_root p ps ->
  reads_from u p a x ->
  forall s, fetch (memory s) p = Some a ->
  forall d (k : list rv -> exec A) t y,
    operands E false [u;v] k d s = Some (Returned t y) ->
    forall order run, arranged A [u;v] order run ->
      run k d s = Some (Returned t y).
Proof.
  intros * U V Empty Spent Names Away Read s Get d k t y Source order run Plan.
  destruct (moves_trials _ _ _ _ U V Empty Spent) as [I [_ All]].
  unfold operands,among,free in Source. rewrite I,All in Source. cbv beta iota in Source.
  apply trial_return in Source. cbn [in_turn] in Source. rewrite U,V in Source.
  unfold chain at 1 in Source.
  rewrite (watched_read _ _ _ Empty (Read s Get) d) in Source.
  cbv beta iota zeta in Source. unfold chain at 1 in Source.
  destruct (watched v d s) as [[b z| | |]|] eqn:Step;try discriminate.
  destruct (watched_other v ps p Names Away d s b z Step) as [Run Same].
  rewrite Get in Same.
  destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];unfold chain;
    [rewrite (Read s Get d),Run|rewrite Run,(Read b Same d)];exact Source.
Qed.

Theorem observed_exits : forall A E u v m ms ps p a x,
  kind u = Action -> kind v = Action -> spent u = [] -> spent v = m::ms ->
  (forall t, addresses_now (spent v) t ps) -> avoids_root p ps ->
  reads_from u p a x ->
  forall s, fetch (memory s) p = Some a ->
  forall (k : list rv -> exec A) t y, ends (operands E false [u;v] k) s (Returned t y) ->
  forall order run, arranged A [u;v] order run -> ends (run k) s (Returned t y).
Proof.
  intros * U V Empty Spent Names Away Read s Get k t y [h Returns] order run Plan.
  exists h. intros d Ge.
  exact (observed_pair A E u v m ms ps p a x U V Empty Spent Names Away Read s Get
    d k t y (Returns d Ge) order run Plan).
Qed.
