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
From CppL Require Import NativeKernelAdaptiveReplay NativeKernelDirectCutoff.
From CppL Require Import NativeKernelOrderDepthTest NativeKernelOrderTrace NativeKernelTraceReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Section Peak.
Variable E : platform.
Variable us : list operand.
Variable k : list rv -> exec rv.
Variable s : state.
Hypothesis Good : valid_arguments E us.
Hypothesis Body : forall rs, depths_valid E (k rs).

Lemma policy_stability : forall pick, persistent (adaptive_order rv pick us k).
Proof.
  intros pick. exact (valid_persistent E _ (adaptive_valid E pick us k Good Body)).
Qed.

Theorem profile_script : forall pick d o, adaptive_order rv pick us k d s = Some o ->
  exists plan, In plan (ballots (length us)) /\
    forall j h, adaptive_order rv pick us h j s = adaptive_order rv (scripted plan) us h j s.
Proof.
  intros * Step.
  destruct (completed_arrangement _ _ _ _ _ _ _ (valid_steady E us Good) Step)
    as (order & run & Arr & Same).
  destruct (scripted_order _ _ _ _ Arr) as (p & Valid & Replay).
  exists p. split;[now apply ballot_membership|]. intros. now rewrite Same,Replay.
Qed.

Theorem profile_cutoff : forall n o,
  (exists pick, cutoff (adaptive_order rv pick us k) s n o) <->
  exists plan, In plan (ballots (length us)) /\ cutoff (compile_plan rv plan us k) s n o.
Proof.
  intros. split.
  - intros [pick Cut].
    destruct (profile_script pick n o (cutoff_start _ _ _ _ Cut)) as (p & Member & Same).
    exists p. split;[assumption|]. apply ballot_membership in Member.
    intros d. now rewrite <- (compiled_replay rv p us Member),<- Same,Cut.
  - intros (p & Member & Cut). apply ballot_membership in Member.
    exists (scripted p). intros d. now rewrite (compiled_replay rv p us Member),Cut.
Qed.

Theorem all_cutoffs : forall n, all_at rv us k s n <->
  forall pick, exists d o, d <= n /\ cutoff (adaptive_order rv pick us k) s d o.
Proof.
  intros. split.
  - intros All pick. destruct (All pick) as [o Step].
    destruct (answer_cutoff E _ (adaptive_valid E pick us k Good Body) _ _ _ Step) as [d Cut].
    exists d,o. split;[|assumption].
    exact (proj1 (proj1 (cutoff_result _ _ _ _ Cut n o) Step)).
  - intros All pick. destruct (All pick) as (d & o & High & Cut).
    exists o. apply (proj2 (cutoff_result _ _ _ _ Cut n o)). now split.
Qed.

Theorem scan_upper : forall limit, all_at rv us k s limit ->
  forall pick d o, cutoff (adaptive_order rv pick us k) s d o ->
  d <= scan_depth rv us k s limit.
Proof.
  intros * Ready pick d o Cut.
  destruct (scan_success rv us k s limit Ready pick) as [v Done].
  exact (proj1 (proj1 (cutoff_result _ _ _ _ Cut _ v) Done)).
Qed.

Theorem scan_attained : forall limit, all_at rv us k s limit ->
  exists pick o, cutoff (adaptive_order rv pick us k) s (scan_depth rv us k s limit) o.
Proof.
  intros * Ready. pose proof (proj1 (all_cutoffs _) (scan_success _ _ _ _ _ Ready)) as All.
  destruct (scan_predecessor rv us k s limit) as [Zero|[p Bad]].
  - destruct (All (scripted [])) as (m & o & Le & Cut).
    exists (scripted []),o. replace (scan_depth rv us k s limit) with m by lia. assumption.
  - destruct (All (scripted p)) as (m & o & Le & Cut).
    pose proof (proj2 (check_counterexample _ _ _ _ _ _ Bad)) as Fail.
    exists (scripted p),o. rewrite Cut in Fail.
    destruct (Nat.leb m (scan_depth rv us k s limit - 1)) eqn:Test;[discriminate|].
    apply Nat.leb_gt in Test. replace (scan_depth rv us k s limit) with m by lia. assumption.
Qed.

Theorem scan_script : forall limit, all_at rv us k s limit ->
  exists plan o, valid_positions (length us) plan /\
    cutoff (compile_plan rv plan us k) s (scan_depth rv us k s limit) o.
Proof.
  intros * Ready. destruct (scan_attained _ Ready) as (pick & o & Cut).
  destruct (proj1 (profile_cutoff _ o) (ex_intro _ pick Cut)) as (p & Member & Bound).
  exists p,o. split;[now apply ballot_membership|assumption].
Qed.

Theorem scan_sharp : forall limit, all_at rv us k s limit ->
  exists plan o, valid_positions (length us) plan /\
    forall j, (adaptive_order rv (scripted plan) us k j s = Some o <-> all_at rv us k s j).
Proof.
  intros * Ready. destruct (scan_script _ Ready) as (p & o & Valid & Cut).
  exists p,o. split;[assumption|]. intro j.
  rewrite (compiled_replay rv p us Valid),(cutoff_result _ _ _ _ Cut j o),
    (scan_optimal rv us k s policy_stability limit Ready j). tauto.
Qed.
End Peak.
