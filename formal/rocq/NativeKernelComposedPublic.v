From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxOperandSelection NativeKernelEncoding NativeKernelObjects KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelInterleavedGuards NativeKernelSystemFrame
  NativeKernelUniversalPublication NativeKernelLivePublication NativeKernelCallerLifetime
  NativeKernelArgumentOwners NativeKernelObservedInputs NativeKernelImageStorage
  NativeKernelMemoryEntry NativeKernelPublicHistory NativeKernelSystemPublication
  NativeKernelPublicStack NativeKernelStackExecution NativeKernelRecursiveBindings NativeKernelDepth NativeKernelGroupedDispatch NativeKernelReboundPublic
  NativeKernelGroupedPublic NativeKernelCrossDispatch NativeKernelRequestBatch
  NativeKernelBatchTrace NativeKernelBatchAgreement NativeKernelStackSeries NativeKernelCrossPublic NativeKernelDividedDispatch NativeKernelDividedPublic NativeKernelComposedDispatch.
Import ListNotations.
Local Open Scope nat_scope.

Definition policies := forall E, composed_policy E.
Definition composed_entry (pick : policies) c :=
  composed_kernel (machine c) (pick (machine c)) entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Theorem composed_public : forall pick c d s,
  composed_entry pick c d s = public_entry c d s.
Proof. intros. apply composed_result. Qed.

Theorem composed_batch : forall qs (select : request division_policy -> policies) d s,
  checked_batch composed_entry (map (replace_choice select) qs) d s =
    checked_batch divided_entry qs d s.
Proof.
  intros. apply replace_checked. intros. now rewrite composed_public, divided_public.
Qed.

(* One bound still suffices if the choice of a whole family of
   initialization policies depends on the request at each position. *)
Theorem composed_uniform : forall qs s, batch_valid s qs = true ->
  exists events t k, record_batch divided_entry s qs events t /\
    forall (select : request division_policy -> policies) d, k <= d ->
    checked_batch composed_entry (map (replace_choice select) qs) d s = Some (events,t).
Proof.
  intros qs s Valid.
  destruct (proj1 (checked_completion _ divided_total qs s) Valid) as (events & t & k & All).
  exists events,t,k. split.
  - apply (batch_reconstruct _ divided_total). now exists k.
  - intros. rewrite composed_batch. now apply All.
Qed.

Theorem composed_checked : forall pick c im d o, check_caller c im (before c) = true ->
  composed_entry pick c d (before c) = Some o ->
  stack_exit c im o /\ o <> Undefined /\ o <> Terminated /\
  forall other j, d <= j -> composed_entry other c j (before c) = Some o.
Proof.
  intros * Check Run.
  pose proof Run as CapturedRun. rewrite composed_public in CapturedRun.
  pose proof (proj2 (proj2 (execution_from_stack _ _ Check)) _ (SourceDepth c _ d CapturedRun)) as Exit.
  pose proof (proj1 Exit) as [_ [_ [U [T _]]]].
  split; [exact Exit|]. split; [exact U|]. split; [exact T|].
  intros. eapply composed_deeper; eassumption.
Qed.

Theorem composed_publishes : forall c im pick d t r p,
  check_caller c im (before c) = true ->
  composed_entry pick c d (before c) = Some (Returned t r) ->
  verdict_of r = Publishes p ->
  publication c t r p /\ check_caller c im t = true /\
  forall u v q, checked_run c (Returned u v) -> verdict_of v = Publishes q -> r = v /\ p = q.
Proof.
  intros * Check Run Pub. rewrite composed_public in Run.
  exact (checked_publication _ _ _ _ _ Check (SourceDepth c _ d Run) Pub).
Qed.
