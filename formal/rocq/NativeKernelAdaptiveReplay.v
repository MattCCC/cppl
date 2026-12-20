From Stdlib Require Import String List Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxDepth NativeCxxProgramDepth NativeCxxOperandSelection NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxEquations NativeKernelProgram NativeKernelDepth
  NativeKernelEntryOrder NativeKernelCallSites NativeKernelVariableOrder NativeKernelFloatFactoryResults.
From CppL Require Import NativeKernelDirectDepths NativeKernelDirectReplay NativeKernelMotivePrediction.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
From CppL Require Import NativeKernelOrderUniform NativeKernelOrderStability.
From CppL Require Import NativeCxxArgumentOrder NativeKernelFiniteReplay.
From CppL Require Import NativeKernelAdaptiveDepths NativeKernelAdaptiveLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Definition replay_value t r (u : state) (y : rv) := memory u = memory t /\ y = r.
Definition replay_refusal E t (u : state) e :=
  memory u = memory t /\ only_allocation e /\ served E e.

Lemma replay_post : forall E t r o,
  concrete_exit E t r o <-> meets_exit (replay_value t r) (replay_refusal E t) o.
Proof.
  intros. split.
  - intros [Exit Error]. destruct Exit.
    + split;[assumption|reflexivity].
    + split;[assumption|now split].
  - destruct o;cbn [meets_exit];try contradiction.
    + intros [Heap ->]. split;[now constructor|exact I].
    + intros [Heap [Alloc Denied]]. split;[now constructor|assumption].
Qed.

Theorem replay_wp : forall E t r s m, depths_valid E m ->
  (finite_replay E t r s m <-> wp m (replay_value t r) (replay_refusal E t) s).
Proof.
  intros * Valid. split.
  - intros [[d [o Done]] All]. exists o. split.
    + exact (depth_result _ _ Valid _ _ _ Done).
    + exact (proj1 (replay_post E t r o) (All _ _ Done)).
  - intros (o & End & Post). split.
    + destruct End as [n Done]. exists n,o. apply Done. lia.
    + intros d a Step. rewrite (depth_only_exit E m Valid s o End d a Step).
      apply replay_post. exact Post.
Qed.

Definition replay_orders E t r s us (k : list rv -> exec rv) :=
  forall order run, arranged rv us order run -> finite_replay E t r s (run k).

Theorem replay_orders_wp : forall E t r s us k,
  valid_arguments E us -> (forall rs, depths_valid E (k rs)) ->
  (replay_orders E t r s us k <->
   all_orders us k (replay_value t r) (replay_refusal E t) s).
Proof.
  intros * Good Body. split.
  - intros All order Perm. split;[now apply every_order|].
    intros run Arr. apply replay_wp;[exact (arranged_valid E _ _ _ Arr Good k Body)|now apply (All order)].
  - intros All order run Arr.
    apply replay_wp;[exact (arranged_valid E _ _ _ Arr Good k Body)|].
    exact (proj2 (All order (arrangement_permutation rv _ _ _ Arr)) run Arr).
Qed.

Theorem replay_policies : forall E t r s us k,
  valid_arguments E us -> (forall rs, depths_valid E (k rs)) ->
  (replay_orders E t r s us k <->
   forall pick, finite_replay E t r s (adaptive_order rv pick us k)).
Proof.
  intros * Good Body. rewrite (replay_orders_wp _ _ _ _ _ _ Good Body).
  rewrite (adaptive_equivalent _ _ _ _ _ _ (valid_steady E us Good)). split.
  - intros All pick. apply replay_wp;[now apply adaptive_valid|apply All].
  - intros All pick. apply replay_wp;[now apply adaptive_valid|apply All].
Qed.

Theorem replay_bound : forall E t r s us k,
  valid_arguments E us -> (forall rs, depths_valid E (k rs)) ->
  replay_orders E t r s us k ->
  exists n, forall pick, exists o, concrete_exit E t r o /\
    forall d, n <= d -> adaptive_order rv pick us k d s = Some o.
Proof.
  intros * Good Body All.
  apply (replay_orders_wp _ _ _ _ _ _ Good Body) in All.
  apply orders_common_finish in All as [n All].
  exists n. intros pick.
  destruct (common_adaptive _ _ _ _ _ _ _ (valid_steady E us Good) All pick)
    as (o & Post & Done).
  exists o. split;[now apply replay_post|assumption].
Qed.

Theorem replay_tests : forall E t r s us k,
  valid_arguments E us -> (forall rs, depths_valid E (k rs)) ->
  (replay_orders E t r s us k <->
   forall plan, In plan (ballots (length us)) ->
     finite_replay E t r s (compile_plan rv plan us k)).
Proof.
  intros * Good Body. rewrite (replay_orders_wp _ _ _ _ _ _ Good Body),ballot_wp.
  split;intros All plan Member;apply replay_wp;
    [exact (arranged_valid E _ _ _ (compiled_arrangement rv plan us) Good k Body)|now apply All
    |exact (arranged_valid E _ _ _ (compiled_arrangement rv plan us) Good k Body)|now apply All].
Qed.
