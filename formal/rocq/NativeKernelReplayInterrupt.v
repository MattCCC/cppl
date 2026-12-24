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
From CppL Require Import NativeKernelRunRequests NativeKernelPolicyRequests.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Section ArgumentExits.
Variables (E : platform) (t : state) (r : rv) (s : state) (pick : next_pick)
  (us : list operand) (k : list rv -> exec rv).
Hypothesis Replay : finite_replay E t r s (adaptive_order rv pick us k).

Theorem probe_total : exists d o, probe pick us d s = Some o.
Proof.
  destruct (proj1 Replay) as (d & o & Done).
  exists d. exact (completion_requires_probe _ _ _ _ _ _ _ Done).
Qed.

Theorem stopped_defined : forall d,
  ~ stopped pick us d s InvalidExecution /\ ~ stopped pick us d s ForcedTermination.
Proof.
  intro d. destruct (finite_defined _ _ _ _ _ Replay d) as [Safe Returns].
  split;intros [_ Abort];[exact (Safe (Abort rv k))|exact (Returns (Abort rv k))].
Qed.

Theorem probe_early_refusal : forall d u e, before_body pick us d s u e ->
  memory u = memory t /\ only_allocation e /\ served E e.
Proof.
  intros * Early. exact (finite_refusal _ _ _ _ _ Replay d u e (early_skips_body _ _ _ _ _ _ Early rv k)).
Qed.

Theorem probe_late_refusal : forall d u e, in_body pick us d s k u e ->
  memory u = memory t /\ only_allocation e /\ served E e.
Proof.
  intros * Late. exact (finite_refusal _ _ _ _ _ Replay d u e
    (proj2 (throw_classification _ _ _ _ _ _ _) (or_intror Late))).
Qed.

Theorem probe_stop_cases : forall d reason, stopped pick us d s reason ->
  reason = PendingDepth \/ exists u e, reason = Thrown u e /\
    memory u = memory t /\ only_allocation e /\ served E e.
Proof.
  intros d [] Stop.
  - now left.
  - right. eexists. eexists. split;[reflexivity|exact (probe_early_refusal _ _ _ Stop)].
  - contradiction (proj1 (stopped_defined d)).
  - contradiction (proj2 (stopped_defined d)).
Qed.

Theorem probe_no_missing : forall d o, adaptive_order rv pick us k d s = Some o ->
  ~ stopped pick us d s PendingDepth.
Proof.
  intros * Done [_ Abort]. pose proof (Abort rv k) as NoneHere.
  unfold adaptive_order in Done. rewrite Done in NoneHere. discriminate.
Qed.

Theorem operand_exit : forall d o, probe pick us d s = Some o ->
  (exists u args, o = Returned u args /\ length args = length us /\
    computed d (touched (itinerary pick us d s) us) s u (fetch (itinerary pick us d s) args)) \/
  (exists u e, o = Raised u e /\ memory u = memory t /\ only_allocation e /\ served E e /\
    first_stop d s (touched (itinerary pick us d s) us) (Thrown u e)).
Proof.
  intros d [u args|u e| |] Step.
  - left. exists u,args. split;[reflexivity|exact (proj2 (proj2 (body_position _ _ _ _ _ _ Step)))].
  - right. exists u,e.
    pose proof (proj1 (probe_interrupted pick us d s (Thrown u e)) Step) as Early.
    destruct (probe_early_refusal _ _ _ Early) as [Heap [Kind Service]].
    split;[reflexivity|]. split;[assumption|]. split;[assumption|]. split;[assumption|exact (proj1 Early)].
  - exfalso. exact (proj1 (stopped_defined d) (proj1 (probe_interrupted _ _ _ _ InvalidExecution) Step)).
  - exfalso. exact (proj2 (stopped_defined d) (proj1 (probe_interrupted _ _ _ _ ForcedTermination) Step)).
Qed.

(* ps are texts of the operands and body is one of k. *)
Theorem granted_probe : forall ps body, written E us ps -> (forall rs, performs E (k rs) (body rs)) ->
  grants_policy E pick us k ps body s ->
  exists d u args, invoked pick us d s u args /\ length args = length us /\
    exists v, k args d u = Some (Returned v r) /\ memory v = memory t.
Proof.
  intros ps body Texts Body Grant.
  destruct (proj1 (finite_unfailed _ _ _ _ _ (policy_outcome E pick us k ps body s Texts Body Grant) Replay))
    as (d & v & Done & Heap).
  apply probe_success in Done as (u & args & Step & Result).
  exists d,u,args. split;[assumption|]. split.
  - exact (proj1 (proj2 (probe_parameters _ _ _ _ _ _ Step))).
  - now exists v.
Qed.

End ArgumentExits.
