From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxOperandSelection NativeKernelEncoding NativeKernelObjects KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelInterleavedGuards NativeKernelSystemFrame
  NativeKernelUniversalPublication NativeKernelLivePublication NativeKernelCallerLifetime
  NativeKernelArgumentOwners NativeKernelObservedInputs NativeKernelImageStorage
  NativeKernelMemoryEntry NativeKernelPublicHistory NativeKernelSystemPublication
  NativeKernelPublicStack NativeKernelStackExecution NativeKernelRecursiveBindings NativeKernelDepth NativeKernelGroupedDispatch NativeKernelReboundPublic
  NativeKernelGroupedPublic NativeKernelCrossDispatch NativeKernelRequestBatch
  NativeKernelBatchTrace NativeKernelBatchAgreement NativeKernelStackSeries.
Import ListNotations.
Local Open Scope nat_scope.

Definition crossed_entry pick c := crossed_kernel pick (machine c) entry_point
  [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Theorem crossed_public_depth : forall pick c d s,
  crossed_entry pick c d s = public_entry c d s.
Proof. intros. apply crossed_exact. Qed.

Theorem crossed_all_groups : forall pick groups c d s,
  crossed_entry pick c d s = grouped_entry groups c d s.
Proof. intros. now rewrite crossed_public_depth, grouped_public_depth. Qed.

Theorem crossed_total : completes crossed_entry.
Proof.
  intros c im Check pick. destruct (execution_from_stack _ _ Check) as [All [_ Safe]].
  destruct (All Captured) as [o [Run _]]. exists o. split.
  - apply crossed_ends. exact Run.
  - exact (Safe _ (plan_is_checked Captured c o Run)).
Qed.

Theorem crossed_publication : forall c im pick d t r p,
  check_caller c im (before c) = true ->
  crossed_entry pick c d (before c) = Some (Returned t r) ->
  verdict_of r = Publishes p ->
  publication c t r p /\ check_caller c im t = true /\
  forall other j u v q, crossed_entry other c j (before c) = Some (Returned u v) ->
    verdict_of v = Publishes q -> t = u /\ r = v /\ p = q.
Proof.
  intros * Check Run Pub.
  pose (groups := (fun _ _ _ _ _ _ _ => left_to_right) : dispatch_policy).
  rewrite (crossed_all_groups _ groups) in Run.
  destruct (grouped_publication _ _ _ _ _ _ _ Check Run Pub) as [Safe [Keep Unique]].
  split; [exact Safe|]. split; [exact Keep|].
  intros * Again Verdict. rewrite (crossed_all_groups _ groups) in Again.
  exact (Unique _ _ _ _ _ Again Verdict).
Qed.

Theorem crossed_uniform : forall qs s, batch_valid s qs = true ->
  exists events t k, record_batch crossed_entry s qs events t /\
    forall select d, k <= d ->
    checked_batch crossed_entry (map (replace_choice select) qs) d s = Some (events,t).
Proof.
  intros qs s Valid.
  destruct (proj1 (checked_completion _ crossed_total qs s) Valid) as (events & t & k & All).
  exists events,t,k. split.
  - apply (batch_reconstruct _ crossed_total). now exists k.
  - intros select d Le. rewrite (replace_checked select crossed_entry crossed_entry);
      [now apply All|intros; now rewrite !crossed_public_depth].
Qed.

Theorem crossed_vs_groups : forall qs (select : request dispatch_policy -> cross_policy) d s,
  checked_batch crossed_entry (map (replace_choice select) qs) d s =
    checked_batch grouped_entry qs d s.
Proof. intros. apply replace_checked. intros. apply crossed_all_groups. Qed.
