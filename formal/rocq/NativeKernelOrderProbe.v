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
From CppL Require Import NativeKernelOrderPrefix NativeKernelOrderPartition NativeKernelOrderResults.
From CppL Require Import NativeKernelOrderExecution.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition probe pick us := adaptive_order (list rv) pick us (@ret (list rv)).
Definition stopped pick us d s cause := halted pick (length us) [] us d s cause.

Theorem probe_interrupted : forall pick us d s cause,
  probe pick us d s = interrupted (list rv) cause <-> stopped pick us d s cause.
Proof.
  intros. split.
  - intros Hit. destruct (execution_split pick (length us) [] us d s (le_n _))
      as [[_ (t & vs & C & Run)]|[a [Stop Abort]]].
    + unfold probe,adaptive_order in Hit. rewrite Run in Hit. destruct cause;discriminate.
    + assert (Eq : cause = a).
      { apply (interrupted_injective (list rv)). rewrite <- Hit. apply Abort. }
      subst. now split.
  - intros [_ Abort]. apply Abort.
Qed.

Theorem probe_gathered : forall pick us d s,
  gathered pick (length us) [] us d s <->
  exists t args, probe pick us d s = Some (Returned t args).
Proof.
  intros. split.
  - intros [_ (t & vs & _ & Run)].
    exists t,(restore (itinerary pick us d s) vs). exact (Run _ (@ret (list rv))).
  - intros (t & args & Hit). destruct (execution_split pick (length us) [] us d s (le_n _))
      as [G|[cause [_ Abort]]];[assumption|].
    unfold probe,adaptive_order in Hit. rewrite Abort in Hit. destruct cause;discriminate.
Qed.

Theorem probe_parameters : forall pick us d s t args,
  probe pick us d s = Some (Returned t args) ->
  let plan := itinerary pick us d s in
  valid_positions (length us) plan /\ length args = length us /\
  computed d (read_plan plan us) s t (fetch plan args).
Proof.
  intros * Step plan.
  destruct (proj2 (probe_gathered pick us d s) (ex_intro _ t (ex_intro _ args Step)))
    as [Good (w & vs & C & Run)].
  change (valid_positions (length us) plan) in Good.
  change (computed d (touched plan us) s w vs) in C.
  pose proof (computed_length _ _ _ _ _ C) as Size.
  change (length vs = length (touched (itinerary pick us d s) us)) in Size.
  rewrite touched_exact in Size. change (length vs = length plan) in Size. rewrite (proj1 Good) in Size.
  unfold probe,adaptive_order in Step. rewrite Run in Step. unfold ret in Step.
  injection Step as EqW EqArgs. subst w args.
  fold (itinerary pick us d s). fold plan.
  split;[assumption|]. split;[now rewrite restore_length|].
  rewrite fetch_restore;[|now rewrite Size]. rewrite (proj2 (complete_partition _ _ Good)) in C.
  exact C.
Qed.

Theorem probe_continue : forall pick us d s t args,
  probe pick us d s = Some (Returned t args) ->
  forall A k, adaptive_order A pick us k d s = k args d t.
Proof.
  intros * Step.
  destruct (proj2 (probe_gathered pick us d s) (ex_intro _ t (ex_intro _ args Step)))
    as [_ (w & vs & _ & Run)].
  unfold probe,adaptive_order in Step. rewrite Run in Step. unfold ret in Step.
  injection Step as <- <-. exact Run.
Qed.

Theorem probe_factor : forall A pick us (k : list rv -> exec A) d s,
  adaptive_order A pick us k d s = chain (probe pick us) k d s.
Proof.
  intros. unfold chain. destruct (probe pick us d s) as [[t args|t e| |]|] eqn:Step.
  - exact (probe_continue _ _ _ _ _ _ Step A k).
  - exact (proj2 (proj1 (probe_interrupted pick us d s (Thrown t e)) Step) A k).
  - exact (proj2 (proj1 (probe_interrupted pick us d s InvalidExecution) Step) A k).
  - exact (proj2 (proj1 (probe_interrupted pick us d s ForcedTermination) Step) A k).
  - exact (proj2 (proj1 (probe_interrupted pick us d s PendingDepth) Step) A k).
Qed.

Theorem probe_success : forall A pick us (k : list rv -> exec A) d s t y,
  adaptive_order A pick us k d s = Some (Returned t y) <->
  exists v args, probe pick us d s = Some (Returned v args) /\ k args d v = Some (Returned t y).
Proof.
  intros. split.
  - rewrite probe_factor. unfold chain. destruct (probe pick us d s) as [[v args|v e| |]|];
      try discriminate. intros Step. now exists v,args.
  - intros (v & args & Hit & Step). now rewrite (probe_continue _ _ _ _ _ _ Hit).
Qed.

Theorem probe_exception : forall A pick us (k : list rv -> exec A) d s t e,
  adaptive_order A pick us k d s = Some (Raised t e) <->
  stopped pick us d s (Thrown t e) \/
  exists v args, probe pick us d s = Some (Returned v args) /\ k args d v = Some (Raised t e).
Proof.
  intros. rewrite <- probe_interrupted,probe_factor. unfold chain. split.
  - destruct (probe pick us d s) as [[v args|v a| |]|];try discriminate;intros Step.
    + right. now exists v,args.
    + injection Step as -> ->. now left.
  - intros [Stop|(v & args & Hit & Step)];[now rewrite Stop|now rewrite Hit].
Qed.

Theorem probe_failure_exclusive : forall pick us d s cause, stopped pick us d s cause ->
  forall t args, probe pick us d s <> Some (Returned t args).
Proof.
  intros * Stop t args. rewrite <- probe_interrupted in Stop. rewrite Stop. destruct cause;discriminate.
Qed.
