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
From CppL Require Import NativeKernelAdaptiveSites NativeKernelOrderTrace NativeKernelTraceReplay NativeKernelOrderPartition NativeKernelOrderResults NativeKernelOrderPrefix NativeKernelOrderExecution NativeKernelOrderProbe NativeKernelProbeDepth.
From CppL Require Import NativeKernelOrderInterrupt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Definition argument_cut pick us s n o := forall d,
  probe pick us d s = if Nat.leb n d then Some o else None.

Theorem argument_threshold : forall pick us s, steady_arguments us ->
  forall d o, probe pick us d s = Some o -> exists n, argument_cut pick us s n o.
Proof.
  intros * Good d. induction d as [|d IH];intros o Done.
  - exists 0. intro j. exact (probe_persistent pick us Good _ _ _ Done j (Nat.le_0_l j)).
  - destruct (probe pick us d s) as [a|] eqn:Earlier.
    + pose proof (probe_persistent pick us Good _ _ _ Earlier (S d) ltac:(lia)) as Same.
      rewrite Done in Same. injection Same as <-. apply IH. reflexivity.
    + exists (S d). intro j. destruct (Nat.leb (S d) j) eqn:Test.
      * apply Nat.leb_le in Test. exact (probe_persistent pick us Good _ _ _ Done _ Test).
      * apply Nat.leb_gt in Test. destruct (probe pick us j s) as [a|] eqn:Hit;[|reflexivity].
        rewrite (probe_persistent pick us Good _ _ _ Hit d ltac:(lia)) in Earlier. discriminate.
Qed.

Lemma argument_start : forall pick us s n o, argument_cut pick us s n o ->
  probe pick us n s = Some o.
Proof. intros * Cut. now rewrite Cut,Nat.leb_refl. Qed.

Theorem argument_unique : forall pick us s n o m a,
  argument_cut pick us s n o -> argument_cut pick us s m a -> n = m /\ o = a.
Proof.
  intros * L R. pose proof (argument_start _ _ _ _ _ L) as Left.
  pose proof (argument_start _ _ _ _ _ R) as Right.
  rewrite R in Left. rewrite L in Right.
  destruct (Nat.leb m n) eqn:X;[|discriminate].
  destruct (Nat.leb n m) eqn:Y;[|discriminate].
  apply Nat.leb_le in X,Y. split;[lia|congruence].
Qed.

Theorem argument_lower : forall pick us k s n o m a,
  argument_cut pick us s n o -> cutoff (adaptive_order rv pick us k) s m a -> n <= m.
Proof.
  intros * Arg Call. destruct (completion_requires_probe _ _ _ _ _ _ _ (cutoff_start _ _ _ _ Call))
    as [v Done]. rewrite Arg in Done.
  destruct (Nat.leb n m) eqn:Test;[now apply Nat.leb_le|discriminate].
Qed.

Theorem early_cutoff : forall pick us s n t e,
  argument_cut pick us s n (Raised t e) ->
  forall k, cutoff (adaptive_order rv pick us k) s n (Raised t e).
Proof.
  intros * Arg k j. rewrite probe_factor. unfold chain. rewrite Arg.
  now destruct (Nat.leb n j).
Qed.

Theorem invoked_cutoff : forall pick us k s n t args m o,
  argument_cut pick us s n (Returned t args) -> cutoff (k args) t m o ->
  cutoff (adaptive_order rv pick us k) s (Nat.max n m) o.
Proof.
  intros * Arg Body j. rewrite probe_factor. unfold chain. rewrite Arg.
  destruct (Nat.leb n j) eqn:X.
  - rewrite Body. destruct (Nat.leb m j) eqn:Y;destruct (Nat.leb (Nat.max n m) j) eqn:Z;
      try reflexivity;apply Nat.leb_le in X;
      (apply Nat.leb_le in Y || apply Nat.leb_gt in Y);
      (apply Nat.leb_le in Z || apply Nat.leb_gt in Z);lia.
  - destruct (Nat.leb (Nat.max n m) j) eqn:Z;[|reflexivity].
    apply Nat.leb_gt in X. apply Nat.leb_le in Z. lia.
Qed.

Theorem invoked_exact : forall pick us k s n t args m o j a,
  argument_cut pick us s n (Returned t args) -> cutoff (k args) t m o ->
  cutoff (adaptive_order rv pick us k) s j a -> j = Nat.max n m /\ a = o.
Proof.
  intros * Arg Body Call.
  exact (cutoff_unique _ _ _ _ _ _ Call (invoked_cutoff _ _ _ _ _ _ _ _ _ Arg Body)).
Qed.

Theorem invoked_threshold : forall E pick us k s d t args o, steady_arguments us ->
  (forall xs, depths_valid E (k xs)) -> invoked pick us d s t args -> k args d t = Some o ->
  exists n m, n <= d /\ m <= d /\ argument_cut pick us s n (Returned t args) /\
    cutoff (k args) t m o /\ cutoff (adaptive_order rv pick us k) s (Nat.max n m) o.
Proof.
  intros * Good Body Run Step.
  destruct (argument_threshold _ _ _ Good _ _ Run) as [n Arg].
  destruct (answer_cutoff _ _ (Body args) _ _ _ Step) as [m Cut].
  exists n,m. split.
  - unfold invoked in Run. rewrite Arg in Run. destruct (Nat.leb n d) eqn:Test;
      [now apply Nat.leb_le|discriminate].
  - split;[exact (proj1 (proj1 (cutoff_result _ _ _ _ Cut d o) Step))|].
    split;[assumption|]. split;[assumption|]. exact (invoked_cutoff _ _ _ _ _ _ _ _ _ Arg Cut).
Qed.
