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

(* When neither operand spends a named object, the isolated trial
   evaluates the second action in the initial state. The first read
   is needed again after that action, possibly at a larger counter. *)
Lemma clean_right_return : forall A E u v s t x y,
  clean_action u -> clean_action v ->
  ends (act v) s (Returned s x) -> ends (act u) s (Returned t y) ->
  ends (act v) t (Returned t x) ->
  exists h, forall d, h <= d -> forall order run, arranged A [u;v] order run ->
  forall k, operands E false [u;v] k d s = k [y;x] d t /\ run k d s = k [y;x] d t.
Proof.
  intros * One Two [i Read] [j Run] [p After].
  destruct (try_second u v One Two) as [Trials [Spent Check]].
  exists (i+j+p). intros d D order run Plan k.
  specialize (Read d ltac:(lia)). specialize (Run d ltac:(lia)). specialize (After d ltac:(lia)).
  split.
  - unfold operands,among. rewrite Check,Trials,Spent. unfold tried. cbn [in_turn spread].
    destruct (turn E (next s)) as [|[|b]];cbn [nth_error];
      try (unfold attempt;rewrite (proj2 Two));unfold chain;now rewrite ?Read,?Run,?After.
  - destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];unfold chain;
      [rewrite Run,After|rewrite Read,Run];reflexivity.
Qed.

Lemma clean_right_raise : forall A E u v s t x e,
  clean_action u -> clean_action v ->
  ends (act v) s (Returned s x) -> ends (act u) s (Raised t e) ->
  exists h, forall d, h <= d -> forall order run, arranged A [u;v] order run ->
  forall k, operands E false [u;v] k d s = Some (Raised t e) /\ run k d s = Some (Raised t e).
Proof.
  intros * One Two [i Read] [j Run].
  destruct (try_second u v One Two) as [Trials [Spent Check]].
  exists (i+j). intros d D order run Plan k.
  specialize (Read d ltac:(lia)). specialize (Run d ltac:(lia)).
  split.
  - unfold operands,among. rewrite Check,Trials,Spent. unfold tried. cbn [in_turn spread].
    destruct (turn E (next s)) as [|[|b]];cbn [nth_error];
      try (unfold attempt;rewrite (proj2 Two));unfold chain;now rewrite ?Read,?Run.
  - destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];unfold chain;
      [rewrite Run|rewrite Read,Run];reflexivity.
Qed.

Theorem clean_right_orders : forall A E u v s x Q X,
  clean_action u -> clean_action v -> ends (act v) s (Returned s x) ->
  wp (act u) Q X s -> (forall t y, Q t y -> ends (act v) t (Returned t x)) ->
  @same_depth_orders A E [u;v] s.
Proof.
  intros * One Two Read [[t y|t e| |] [End Post]] Stable;try contradiction.
  - destruct (clean_right_return A E u v s t x y One Two Read End (Stable t y Post)) as [h Same].
    exists h. intros d Ge order run Plan k. now rewrite (proj1 (Same d Ge order run Plan k)),
      (proj2 (Same d Ge order run Plan k)).
  - destruct (clean_right_raise A E u v s t x e One Two Read End) as [h Same].
    exists h. intros d Ge order run Plan k. now rewrite (proj1 (Same d Ge order run Plan k)),
      (proj2 (Same d Ge order run Plan k)).
Qed.
