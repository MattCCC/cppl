From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition persistent {A} (m : exec A) :=
  forall d s o, m d s = Some o -> forall j, d <= j -> m j s = Some o.

Definition steady_arguments := Forall (fun u => persistent (act u)).

Lemma split_steady : forall ls u rs,
  steady_arguments (ls ++ u::rs) -> persistent (act u) /\ steady_arguments (ls ++ rs).
Proof.
  unfold steady_arguments. intros * Good. rewrite Forall_app,Forall_cons_iff in Good.
  rewrite Forall_app. tauto.
Qed.

Lemma take_steady : forall i head tail ls u rs, steady_arguments (head::tail) ->
  take_operand i head tail = (ls,u,rs) ->
  persistent (act u) /\ steady_arguments (ls ++ rs).
Proof.
  intros * Good Take. rewrite (proj1 (take_operand_split _ _ _ _ _ _ Take)) in Good.
  now apply split_steady.
Qed.

(* Once a policy has a completed execution, one arrangement suffices at
   every greater depth and for every replacement final continuation. *)
Definition agrees_from A d s (m : evaluation A) us :=
  exists order run, arranged A us order run /\
    forall j, d <= j -> forall k, m k j s = run k j s.

Lemma advance_agrees : forall A d s ls u rs (next : rv -> evaluation A) k out,
  persistent (act u) ->
  advance A ls u next k d s = Some out ->
  (forall r t, act u d s = Some (Returned t r) ->
    next r (splice A ls r k) d t = Some out -> agrees_from A d t (next r) (ls ++ rs)) ->
  agrees_from A d s (advance A ls u next) (ls ++ u::rs).
Proof.
  intros * Stable Done ReturnedCase.
  unfold advance,chain in Done. destruct (act u d s) as [[t r|t e| |]|] eqn:Step;
    try discriminate.
  { destruct (ReturnedCase r t eq_refl Done) as (order & run & Arr & Agree).
    exists (u::order),(advance A ls u (fun _ => run)). split.
    - exact (choose_argument A ls u rs _ _ Arr).
    - intros j High h. unfold advance,chain. rewrite (Stable _ _ _ Step _ High).
      apply Agree. assumption. }
  all: exists (u::ls ++ rs),(advance A ls u (fun _ => in_turn false (ls ++ rs)));
      split;[exact (choose_argument A ls u rs _ _ (source_order A (ls ++ rs)))|];
      intros j High h;unfold advance,chain;now rewrite (Stable _ _ _ Step _ High).
Qed.

Theorem remaining_agrees : forall A pick fuel history us k d s out,
  steady_arguments us ->
  choose_remaining A pick fuel history us k d s = Some out ->
  agrees_from A d s (choose_remaining A pick fuel history us) us.
Proof.
  intros A pick fuel. induction fuel as [|fuel IH];intros history [|head tail] k d s out Good Done;
    try solve [exists [],(fun h => h []);split;[constructor|reflexivity]];try discriminate.
  cbn [choose_remaining] in Done.
  destruct (take_operand (pick history s head tail) head tail) as [[ls u] rs] eqn:Pick.
  destruct (take_steady _ _ _ _ _ _ Good Pick) as [Stable Rest].
  destruct (advance_agrees A d s ls u rs
    (fun r => choose_remaining A pick fuel (r::history) (ls ++ rs)) k out Stable Done
    (fun r t _ Next => IH _ _ _ _ _ _ Rest Next))
    as (order & run & Arr & Agree).
  exists order,run. split.
  - rewrite (proj1 (take_operand_split _ _ _ _ _ _ Pick)). exact Arr.
  - intros j High h. cbn [choose_remaining]. rewrite Pick. now apply Agree.
Qed.

Theorem adaptive_agrees : forall A pick us k d s out, steady_arguments us ->
  adaptive_order A pick us k d s = Some out ->
  agrees_from A d s (adaptive_order A pick us) us.
Proof.
  intros * Good Done. exact (remaining_agrees A pick (length us) [] us k d s out Good Done).
Qed.

Theorem adaptive_stable_plan : forall A pick us k d s out, steady_arguments us ->
  adaptive_order A pick us k d s = Some out ->
  exists plan, In plan (ballots (length us)) /\
    forall j, d <= j -> forall h, adaptive_order A pick us h j s =
      adaptive_order A (scripted plan) us h j s.
Proof.
  intros * Good Done.
  destruct (adaptive_agrees _ _ _ _ _ _ _ Good Done) as (order & run & Arr & Same).
  destruct (scripted_order _ _ _ _ Arr) as (plan & Valid & Replay).
  exists plan. split;[now apply ballot_membership|].
  intros j High h. now rewrite Replay,Same.
Qed.

Theorem adaptive_persistent : forall A pick us (k : list rv -> exec A),
  steady_arguments us ->
  (forall order run, arranged A us order run -> persistent (run k)) ->
  persistent (adaptive_order A pick us k).
Proof.
  intros * Good All d s out Done j High.
  destruct (adaptive_agrees _ _ _ _ _ _ _ Good Done) as (order & run & Arr & Same).
  rewrite (Same d (le_n _) k) in Done. rewrite (Same j High k).
  exact (All _ _ Arr _ _ _ Done _ High).
Qed.
