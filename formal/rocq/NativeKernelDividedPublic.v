From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxOperandSelection NativeKernelEncoding NativeKernelObjects KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelInterleavedGuards NativeKernelSystemFrame
  NativeKernelUniversalPublication NativeKernelLivePublication NativeKernelCallerLifetime
  NativeKernelArgumentOwners NativeKernelObservedInputs NativeKernelImageStorage
  NativeKernelMemoryEntry NativeKernelPublicHistory NativeKernelSystemPublication
  NativeKernelPublicStack NativeKernelStackExecution NativeKernelRecursiveBindings NativeKernelDepth NativeKernelGroupedDispatch NativeKernelReboundPublic
  NativeKernelGroupedPublic NativeKernelCrossDispatch NativeKernelRequestBatch
  NativeKernelBatchTrace NativeKernelBatchAgreement NativeKernelStackSeries NativeKernelCrossPublic NativeKernelDividedDispatch.
Import ListNotations.
Local Open Scope nat_scope.

Definition divided_entry pick c := divided_kernel pick (machine c) entry_point
  [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Theorem divided_public : forall pick c d s,
  divided_entry pick c d s = public_entry c d s.
Proof. intros. apply divided_kernel_exact. Qed.

Theorem divided_total : completes divided_entry.
Proof.
  intros c im Check pick. destruct (execution_from_stack _ _ Check) as [All [_ Safe]].
  destruct (All Captured) as [o [Run _]]. exists o. split.
  - destruct Run as [n Run]. exists n. intros j Le. rewrite divided_public. now apply Run.
  - exact (Safe _ (plan_is_checked Captured c o Run)).
Qed.

Theorem divided_publication : forall c im pick d t r p,
  check_caller c im (before c) = true ->
  divided_entry pick c d (before c) = Some (Returned t r) ->
  verdict_of r = Publishes p ->
  publication c t r p /\ check_caller c im t = true /\
  forall other j u v q, divided_entry other c j (before c) = Some (Returned u v) ->
    verdict_of v = Publishes q -> t = u /\ r = v /\ p = q.
Proof.
  intros * Check Run Pub. rewrite divided_public in Run.
  destruct (checked_publication _ _ _ _ _ Check (SourceDepth c _ d Run) Pub)
    as [Published [Reusable _]].
  split; [exact Published|]. split; [exact Reusable|].
  intros * Again Verdict. rewrite divided_public in Again.
  pose proof (kernel_deeper _ _ _ _ d (d+j) _ ltac:(lia) Run) as R.
  pose proof (kernel_deeper _ _ _ _ j (d+j) _ ltac:(lia) Again) as S.
  rewrite R in S. injection S as <- <-. split; [reflexivity|]. split; [reflexivity|congruence].
Qed.

Theorem divided_vs_single : forall qs (select : request cross_policy -> division_policy) d s,
  checked_batch divided_entry (map (replace_choice select) qs) d s =
    checked_batch crossed_entry qs d s.
Proof.
  intros. apply replace_checked. intros. now rewrite divided_public, crossed_public_depth.
Qed.

Theorem divided_uniform : forall qs s, batch_valid s qs = true ->
  exists events t k, record_batch divided_entry s qs events t /\
    forall select d, k <= d ->
    checked_batch divided_entry (map (replace_choice select) qs) d s = Some (events,t).
Proof.
  intros qs s Valid.
  destruct (proj1 (checked_completion _ divided_total qs s) Valid) as (events & t & k & All).
  exists events,t,k. split.
  - apply (batch_reconstruct _ divided_total). now exists k.
  - intros select d Le. rewrite (replace_checked select divided_entry divided_entry);
      [now apply All|intros; now rewrite !divided_public].
Qed.
