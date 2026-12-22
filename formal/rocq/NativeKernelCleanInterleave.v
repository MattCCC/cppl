From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations.
From CppL Require Import NativeKernelMaskedOperand.
From CppL Require Import NativeKernelTwoEvaluations NativeKernelSpendingTrials.
From CppL Require Import NativeKernelCleanActions NativeKernelSpendingOrders.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* When neither operand spends a named object, the group moves the counter
   on and runs both actions in either order. The first read
   is needed again after that action, possibly at a larger counter. *)
Lemma clean_after_read : forall A E u v s t x y,
  clean_action u -> clean_action v ->
  let s' := State (memory s) (S (next s)) in
  ends (act u) s' (Returned s' x) -> ends (act v) s' (Returned t y) ->
  ends (act u) t (Returned t x) ->
  exists h, forall d, h <= d -> forall order run, arranged A [u;v] order run ->
  forall k, operands E false [u;v] k d s = k [x;y] d t /\ run k d s' = k [x;y] d t.
Proof.
  intros * One Two s' [i Read] [j Run] [p After].
  destruct (try_second u v One Two) as [_ [Spent Check]].
  exists (i+j+p). intros d D order run Plan k.
  specialize (Read d ltac:(lia)). specialize (Run d ltac:(lia)). specialize (After d ltac:(lia)).
  assert (Both : forall order run, arranged A [u;v] order run -> run k d s' = k [x;y] d t).
  { intros o r P. destruct (two_runs _ _ _ _ _ P k) as [->| ->];unfold chain;
      [rewrite Read,Run|rewrite Run,After];reflexivity. }
  destruct (NativeCxxOrderBridge.operands_arranged A E [u;v] k s Spent) as (o & r & P & Same).
  assert (Start : NativeCxxOrderBridge.begun [u;v] s = s')
    by (unfold NativeCxxOrderBridge.begun; rewrite Check; reflexivity).
  split;[rewrite Same,Start;exact (Both o r P)|exact (Both order run Plan)].
Qed.

Lemma clean_after_failure : forall A E u v s t x e,
  clean_action u -> clean_action v ->
  let s' := State (memory s) (S (next s)) in
  ends (act u) s' (Returned s' x) -> ends (act v) s' (Raised t e) ->
  exists h, forall d, h <= d -> forall order run, arranged A [u;v] order run ->
  forall k, operands E false [u;v] k d s = Some (Raised t e) /\ run k d s' = Some (Raised t e).
Proof.
  intros * One Two s' [i Read] [j Run].
  destruct (try_second u v One Two) as [_ [Spent Check]].
  exists (i+j). intros d D order run Plan k.
  specialize (Read d ltac:(lia)). specialize (Run d ltac:(lia)).
  assert (Both : forall order run, arranged A [u;v] order run -> run k d s' = Some (Raised t e)).
  { intros o r P. destruct (two_runs _ _ _ _ _ P k) as [->| ->];unfold chain;
      [rewrite Read,Run|rewrite Run];reflexivity. }
  destruct (NativeCxxOrderBridge.operands_arranged A E [u;v] k s Spent) as (o & r & P & Same).
  assert (Start : NativeCxxOrderBridge.begun [u;v] s = s')
    by (unfold NativeCxxOrderBridge.begun; rewrite Check; reflexivity).
  split;[rewrite Same,Start;exact (Both o r P)|exact (Both order run Plan)].
Qed.

Theorem clean_interleaved : forall A E u v s x Q X,
  clean_action u -> clean_action v ->
  let s' := State (memory s) (S (next s)) in
  ends (act u) s' (Returned s' x) ->
  wp (act v) Q X s' -> (forall t y, Q t y -> ends (act u) t (Returned t x)) ->
  @same_depth_orders A E [u;v] s.
Proof.
  intros * One Two s' Read [[t y|t e| |] [End Post]] Stable;try contradiction;
    destruct (try_second u v One Two) as [_ [Spent Check]];
    assert (Start : (if free false [u;v] then NativeCxxOrderBridge.begun [u;v] s else s) =
      State (memory s) (S (next s)))
      by (unfold free,NativeCxxOrderBridge.begun;rewrite Spent,Check;reflexivity).
  - destruct (clean_after_read A E u v s t x y One Two Read End (Stable t y Post)) as [h Same].
    exists h. intros d Ge order run Plan k. rewrite Start. now rewrite (proj1 (Same d Ge order run Plan k)),
      (proj2 (Same d Ge order run Plan k)).
  - destruct (clean_after_failure A E u v s t x e One Two Read End) as [h Same].
    exists h. intros d Ge order run Plan k. rewrite Start. now rewrite (proj1 (Same d Ge order run Plan k)),
      (proj2 (Same d Ge order run Plan k)).
Qed.
