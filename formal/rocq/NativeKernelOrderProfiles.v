From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
From CppL Require Import NativeKernelOrderUniform NativeKernelOrderStability.
From CppL Require Import NativeKernelOrderTrace.
From CppL Require Import NativeKernelTraceReplay.
From CppL Require Import NativeKernelOrderDepthTest.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Compare sets of complete depth profiles. Observations here may include
   the final clock, no answer, exceptions or even invalid outcomes.
   Transfer itself makes no safety assertion. *)
Section Profiles.
Variable A : Type.
Variable us : list operand.
Variable k : list rv -> exec A.
Variable s : state.

Definition profile (m : exec A) := fun d => m d s.
Definition by_arrangement (P : (nat -> option (outcome state A)) -> Prop) :=
  forall order run, arranged A us order run -> P (profile (run k)).
Definition by_policy (P : (nat -> option (outcome state A)) -> Prop) :=
  forall pick, P (profile (adaptive_order A pick us k)).
Definition respects_profile (P : (nat -> option (outcome state A)) -> Prop) :=
  forall a b, (forall d, a d = b d) -> P a -> P b.

Theorem profile_to_arranged : forall P, respects_profile P ->
  by_policy P -> by_arrangement P.
Proof.
  intros * Respect All order run Arr.
  destruct (scripted_order _ _ _ _ Arr) as (p & _ & Eq).
  exact (Respect _ _ (fun d => Eq k d s) (All (scripted p))).
Qed.

Theorem profile_to_adaptive : forall P, respects_profile P -> steady_arguments us ->
  (forall pick, exists d o, adaptive_order A pick us k d s = Some o) ->
  by_arrangement P -> by_policy P.
Proof.
  intros * Respect Good Total All pick. destruct (Total pick) as (d & o & Hit).
  destruct (completed_arrangement _ _ _ _ _ _ _ Good Hit) as (order & run & Arr & Same).
  exact (Respect _ _ (fun j => eq_sym (Same j k)) (All order run Arr)).
Qed.

Definition eventually_answers (a : nat -> option (outcome state A)) :=
  exists n, forall d, n <= d -> exists o, a d = Some o.

Theorem profile_ballots : forall P, respects_profile P ->
  (by_arrangement P <-> forall plan, In plan (ballots (length us)) ->
    P (profile (compile_plan A plan us k))).
Proof.
  intros * Respect. split.
  - intros All p _. exact (All _ _ (compiled_arrangement _ _ _)).
  - intros All order run Arr.
    destruct (compiled_surjection _ _ _ _ Arr) as (p & Valid & _ & Same).
    exact (Respect _ _ (fun d => Same k d s) (All p (proj2 (ballot_membership _ _) Valid))).
Qed.

Theorem profile_uniform : by_arrangement eventually_answers ->
  exists n, forall d, n <= d -> all_at A us k s d.
Proof.
  intros All.
  destruct (common_tail _ (ballots (length us))
    (fun p d => exists o, compile_plan A p us k d s = Some o)) as [n Bound].
  - intros p _. exact (All _ _ (compiled_arrangement A p us)).
  - exists n. intros d High pick.
    destruct (adaptive_ballot A pick us d s) as (p & Member & Same).
    rewrite Same. exact (Bound d High p Member).
Qed.

Theorem profile_exact : steady_arguments us -> by_arrangement eventually_answers ->
  forall P, respects_profile P -> (by_arrangement P <-> by_policy P).
Proof.
  intros Good Ready P Respect. destruct (profile_uniform Ready) as [n Done].
  split;[|exact (profile_to_arranged _ Respect)].
  apply (profile_to_adaptive _ Respect Good). intros pick. exists n. exact (Done n (le_n _) pick).
Qed.

Theorem profile_member : steady_arguments us -> by_arrangement eventually_answers ->
  forall a, (exists pick, forall d, a d = adaptive_order A pick us k d s) <->
    exists plan, In plan (ballots (length us)) /\ forall d, a d = compile_plan A plan us k d s.
Proof.
  intros Good Ready a. split.
  - destruct (profile_uniform Ready) as [n Done].
    intros [pick Eq]. destruct (Done n (le_n _) pick) as [o Hit].
    destruct (completed_arrangement _ _ _ _ _ _ _ Good Hit) as (order & run & Arr & Same).
    destruct (compiled_surjection _ _ _ _ Arr) as (p & Valid & _ & Replay).
    exists p. split;[now apply ballot_membership|]. intros. now rewrite Eq,Same,Replay.
  - intros (p & Hit & Eq). apply ballot_membership in Hit.
    exists (scripted p). intros. now rewrite (compiled_replay _ _ _ Hit),Eq.
Qed.

Definition eventually_observed (Q : outcome state A -> Prop)
  (a : nat -> option (outcome state A)) :=
  exists o, Q o /\ exists n, forall d, n <= d -> a d = Some o.

Lemma respects_eventual : forall Q, respects_profile (eventually_observed Q).
Proof.
  intros Q a b Eq (o & Post & n & Done).
  exists o. split;[assumption|]. exists n. intros. now rewrite <- Eq,Done.
Qed.

Lemma observed_answers : forall Q, by_arrangement (eventually_observed Q) ->
  by_arrangement eventually_answers.
Proof.
  intros Q All order run Arr.
  destruct (All _ _ Arr) as (o & _ & n & Done).
  exists n. intros. exists o. now apply Done.
Qed.

Theorem adaptive_observation : forall Q, steady_arguments us ->
  (by_arrangement (eventually_observed Q) <-> by_policy (eventually_observed Q)).
Proof.
  intros Q Good. split.
  - intro All. exact (proj1 (profile_exact Good (observed_answers _ All) _ (respects_eventual Q)) All).
  - exact (profile_to_arranged _ (respects_eventual Q)).
Qed.

End Profiles.
