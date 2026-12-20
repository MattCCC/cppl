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
From CppL Require Import NativeKernelAdaptiveSites NativeKernelOrderPeak.
From CppL Require Import NativeKernelOrderProfiles.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Definition classified (Q : outcome state rv -> Prop) (a : nat -> option (outcome state rv)) :=
  exists n o, (forall j, a j = if Nat.leb n j then Some o else None) /\ Q o.

Lemma classified_ext : forall Q, respects_profile rv (classified Q).
Proof.
  intros Q a b Eq (n & o & Cut & Post).
  exists n,o. split;[|assumption]. intros. now rewrite <- Eq,Cut.
Qed.

Lemma classified_eventually : forall Q a, classified Q a -> eventually_observed rv Q a.
Proof.
  intros * (n & o & Cut & Post). exists o. split;[assumption|].
  exists n. intros j High. rewrite Cut. apply Nat.leb_le in High. now rewrite High.
Qed.

Lemma classified_valid : forall E m s Q, depths_valid E m ->
  eventually_observed rv Q (profile rv s m) -> classified Q (profile rv s m).
Proof.
  intros * Good (o & Post & n & Done).
  destruct (answer_cutoff E m Good s n o (Done n (le_n _))) as [b Cut].
  exists b,o. now split.
Qed.

Lemma classified_point : forall Q a, classified Q a ->
  forall d o, a d = Some o -> Q o.
Proof.
  intros * (n & o & Cut & Post) d v Hit.
  rewrite Cut in Hit. destruct (Nat.leb n d);[now injection Hit as <-|discriminate].
Qed.

Theorem classified_answers : forall us k s Q,
  by_arrangement rv us k s (classified Q) ->
  by_arrangement rv us k s (eventually_answers rv).
Proof.
  intros * All. apply (observed_answers rv us k s Q). intros order run Arr.
  exact (classified_eventually _ _ (All _ _ Arr)).
Qed.

Theorem policy_classification : forall us k s Q, steady_arguments us ->
  (by_arrangement rv us k s (classified Q) <-> by_policy rv us k s (classified Q)).
Proof.
  intros * Good. split.
  - intros All.
    exact (proj1 (profile_exact rv us k s Good (classified_answers _ _ _ _ All)
      _ (classified_ext Q)) All).
  - exact (profile_to_arranged rv us k s _ (classified_ext Q)).
Qed.

Theorem classified_bound : forall us k s Q, steady_arguments us ->
  by_arrangement rv us k s (classified Q) ->
  exists b, forall pick, exists n o, n <= b /\
    cutoff (adaptive_order rv pick us k) s n o /\ Q o.
Proof.
  intros * Good All.
  destruct (profile_uniform _ _ _ _ (classified_answers _ _ _ _ All)) as [b Uniform].
  exists b. intros pick.
  destruct (proj1 (policy_classification _ _ _ _ Good) All pick) as (n & o & Cut & Post).
  destruct (Uniform b (le_n _) pick) as [v Hit].
  exists n,o. split;[|now split].
  exact (proj1 (proj1 (cutoff_result (adaptive_order rv pick us k) s n o Cut b v) Hit)).
Qed.

Theorem classified_peak : forall E us k s Q, valid_arguments E us ->
  (forall args, depths_valid E (k args)) ->
  by_arrangement rv us k s (classified Q) ->
  exists p n o, valid_positions (length us) p /\
    cutoff (adaptive_order rv (scripted p) us k) s n o /\ Q o /\
    forall j, all_at rv us k s j <-> n <= j.
Proof.
  intros * Good Body All.
  destruct (profile_uniform _ _ _ _ (classified_answers _ _ _ _ All)) as [b Uniform].
  pose proof (Uniform b (le_n _)) as Ready.
  destruct (scan_script E us k s Good Body b Ready) as (p & o & Valid & Cut).
  exists p,(scan_depth rv us k s b),o. split;[assumption|]. split.
  - intros j. rewrite (compiled_replay rv p us Valid). exact (Cut j).
  - split.
    + exact (classified_point _ _ (All _ _ (compiled_arrangement rv p us))
        _ _ (cutoff_start _ _ _ _ Cut)).
    + exact (scan_optimal rv us k s (policy_stability E us k Good Body) b Ready).
Qed.

Theorem classified_together : forall us k s Q, steady_arguments us ->
  by_arrangement rv us k s (classified Q) ->
  exists bound, forall pick, exists o, Q o /\
    forall j, bound <= j -> adaptive_order rv pick us k j s = Some o.
Proof.
  intros * Good All. destruct (classified_bound _ _ _ _ Good All) as [b Bound].
  exists b. intro pick. destruct (Bound pick) as (n & o & High & Cut & Post).
  exists o. split;[assumption|]. intros j Le.
  apply (proj2 (cutoff_result _ _ _ _ Cut j o)). split;[lia|reflexivity].
Qed.
