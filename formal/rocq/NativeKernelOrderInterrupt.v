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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



(* Return and exception sites during a call. A body exception occurs only
   after every operand has produced a value. A throwing argument is the
   last attempted action, but need not be the last formal parameter. *)
Definition invoked pick us d s v args :=
  probe pick us d s = Some (Returned v args).

Definition before_body pick us d s t e := stopped pick us d s (Thrown t e).

Definition in_body pick us d s (k : list rv -> exec rv) t e :=
  exists v args, invoked pick us d s v args /\ k args d v = Some (Raised t e).

Theorem body_position : forall pick us d s v args, invoked pick us d s v args ->
  let plan := itinerary pick us d s in
  pending plan us = [] /\ Permutation (touched plan us) us /\
  length args = length us /\ computed d (touched plan us) s v (fetch plan args).
Proof.
  intros * Run plan.
  destruct (probe_parameters _ _ _ _ _ _ Run) as [Valid [Size C]].
  destruct (complete_partition _ _ Valid) as [Empty Same].
  split;[assumption|]. unfold plan. rewrite Same. split;[apply plan_permutation|now split].
Qed.

Theorem throw_position : forall pick us d s t e, before_body pick us d s t e ->
  let plan := itinerary pick us d s in
  exists prefix u v values, touched plan us = prefix ++ [u] /\
    Permutation ((prefix ++ [u]) ++ pending plan us) us /\
    computed d prefix s v values /\ act u d v = Some (Raised t e).
Proof.
  intros * [(prefix & u & v & values & Eq & C & Step) _] plan.
  exists prefix,u,v,values. split;[exact Eq|]. split;[|now split].
  rewrite <- Eq. apply argument_partition.
Qed.

Theorem throwing_operand : forall pick us d s t e, before_body pick us d s t e ->
  exists u v, In u us /\ act u d v = Some (Raised t e).
Proof.
  intros * Abort.
  destruct (throw_position _ _ _ _ _ _ Abort) as (ps & u & v & vs & _ & P & _ & Step).
  exists u,v. split;[|assumption]. apply (Permutation_in _ P).
  apply in_or_app. left. apply in_or_app. right. now left.
Qed.

Theorem throw_exclusive : forall pick us d s k t e, before_body pick us d s t e ->
  ~ in_body pick us d s k t e.
Proof.
  intros * Early (v & args & Step & _).
  exact (probe_failure_exclusive _ _ _ _ _ Early _ _ Step).
Qed.

Theorem throw_classification : forall pick us d s k t e,
  adaptive_order rv pick us k d s = Some (Raised t e) <->
  before_body pick us d s t e \/ in_body pick us d s k t e.
Proof. intros. exact (probe_exception _ _ _ _ _ _ _ _). Qed.

Theorem early_persistent : forall pick us d s t e, steady_arguments us ->
  before_body pick us d s t e -> forall j, d <= j -> before_body pick us j s t e.
Proof.
  intros * Good Abort. exact (stop_deeper _ _ _ _ _ Good Abort ltac:(discriminate)).
Qed.

Theorem throw_exclusive_depth : forall pick us d s t e, steady_arguments us ->
  before_body pick us d s t e -> forall j v args, ~ invoked pick us j s v args.
Proof.
  intros * Good Early j v args Run.
  pose proof (early_persistent _ _ _ _ _ _ Good Early (d+j) ltac:(lia)) as Still.
  exact (probe_failure_exclusive _ _ _ _ _ Still v args
    (probe_persistent pick us Good _ _ _ Run (d+j) ltac:(lia))).
Qed.

Theorem early_skips_body : forall pick us d s t e, before_body pick us d s t e ->
  forall A k, adaptive_order A pick us k d s = Some (Raised t e).
Proof. intros * [_ Stop]. exact Stop. Qed.

Theorem late_args : forall pick us d s k t e, in_body pick us d s k t e ->
  exists v args, length args = length us /\
    computed d (touched (itinerary pick us d s) us) s v (fetch (itinerary pick us d s) args) /\
    k args d v = Some (Raised t e).
Proof.
  intros * (v & args & Run & Step).
  destruct (body_position _ _ _ _ _ _ Run) as [_ [_ [Size C]]]. exists v,args. auto.
Qed.

Theorem late_persistent : forall pick us d s k t e,
  steady_arguments us -> (forall args, persistent (k args)) ->
  in_body pick us d s k t e -> forall j, d <= j -> in_body pick us j s k t e.
Proof.
  intros * Good K (v & args & Run & Step) j High. exists v,args.
  split;[exact (probe_persistent pick us Good _ _ _ Run j High)|exact (K args _ _ _ Step j High)].
Qed.
