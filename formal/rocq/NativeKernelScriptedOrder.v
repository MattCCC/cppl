From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition scripted (plan : list nat) : next_pick :=
  fun history _ _ _ => nth (length history) plan 0.

Definition follows (pick : next_pick) offset (plan : list nat) :=
  forall i pos, nth_error plan i = Some pos ->
    forall history s head rest, length history = offset + i -> pick history s head rest = pos.

Definition valid_positions count (plan : list nat) :=
  length plan = count /\ forall i pos, nth_error plan i = Some pos -> i + pos < count.

Theorem script_follows : forall plan, follows (scripted plan) 0 plan.
Proof.
  intros plan i pos Hit history s head rest Size.
  unfold scripted. rewrite Size. apply nth_error_nth. exact Hit.
Qed.

Lemma follows_next : forall pick offset pos rest, follows pick offset (pos::rest) ->
  follows pick (S offset) rest.
Proof.
  intros * Run i j At hist s u us Size.
  exact (Run (S i) j At hist s u us ltac:(lia)).
Qed.

Lemma follows_first : forall A pick pos plan history fuel ls u rs,
  follows pick (length history) (pos::plan) -> pos = length ls ->
  forall k d s,
  choose_remaining A pick (S fuel) history (ls ++ u::rs) k d s =
    advance A ls u (fun r => choose_remaining A pick fuel (r::history) (ls ++ rs)) k d s.
Proof.
  intros * Run -> k d s.
  destruct (ls ++ u::rs) as [|head rest] eqn:Shape;[destruct ls;discriminate|].
  cbn [choose_remaining].
  rewrite (Run 0 _ eq_refl history s head rest ltac:(lia)).
  now rewrite (take_at_position _ _ _ _ _ (eq_sym Shape)).
Qed.

Theorem positions_complete : forall A us order run, arranged A us order run ->
  exists plan, valid_positions (length us) plan /\
  forall pick history, follows pick (length history) plan ->
  forall k d s, choose_remaining A pick (length us) history us k d s = run k d s.
Proof.
  intros * Arr. induction Arr as [|ls u rs order run Tail IH].
  - exists []. split;[split;[reflexivity|intros [|i];discriminate]|reflexivity].
  - destruct IH as (plan & [Count Limit] & Same).
    assert (Size : length (ls ++ u::rs) = S (length (ls ++ rs))).
    { rewrite !length_app. cbn [length]. lia. }
    exists (length ls::plan). split.
    + split;[cbn [length];now rewrite Size,Count|].
      intros [|i] pos Hit.
      * injection Hit as <-. rewrite length_app. cbn [length]. lia.
      * rewrite Size. specialize (Limit i pos Hit). lia.
    + intros pick history Policy k d s. rewrite Size.
      rewrite (follows_first A pick _ plan history _ ls u rs Policy eq_refl).
      unfold advance,chain. destruct (act u d s) as [[t r|t e| |]|];try reflexivity.
      exact (Same pick (r::history) (follows_next _ _ _ _ Policy) _ d t).
Qed.

Theorem scripted_order : forall A us order run, arranged A us order run ->
  exists plan, valid_positions (length us) plan /\
    forall k d s, adaptive_order A (scripted plan) us k d s = run k d s.
Proof.
  intros * Arr. destruct (positions_complete _ _ _ _ Arr) as (plan & Valid & Same).
  exists plan. exact (conj Valid (Same (scripted plan) [] (script_follows plan))).
Qed.

Theorem realizes_permutation : forall A us order, Permutation order us ->
  exists plan run, valid_positions (length us) plan /\ arranged A us order run /\
    forall k d s, adaptive_order A (scripted plan) us k d s = run k d s.
Proof.
  intros * Perm. destruct (every_order A _ _ Perm) as [run Arr].
  destruct (scripted_order _ _ _ _ Arr) as (plan & Valid & Same).
  exists plan,run. exact (conj Valid (conj Arr Same)).
Qed.
