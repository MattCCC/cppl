(* Public execution from a checked caller image. A captured run
   can be observed at any completed depth. A selected run is observed
   at completion. The plan carries choices, never an outcome. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxOperandSelection NativeKernelEncoding NativeKernelObjects KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelInterleavedGuards NativeKernelSystemFrame
  NativeKernelUniversalPublication NativeKernelLivePublication NativeKernelCallerLifetime
  NativeKernelArgumentOwners NativeKernelObservedInputs NativeKernelImageStorage
  NativeKernelMemoryEntry NativeKernelPublicHistory NativeKernelSystemPublication
  NativeKernelPublicStack NativeKernelStackExecution NativeKernelRecursiveBindings.
Import ListNotations.
Local Open Scope nat_scope.

Definition rebound_entry pick c := rebound_kernel pick (machine c) entry_point
  [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Theorem rebound_public_depth : forall pick c d s,
  rebound_entry pick c d s = public_entry c d s.
Proof. intros. apply rebound_exact. Qed.

Theorem rebound_public_ends : forall pick c s o,
  ends (rebound_entry pick c) s o <-> ends (public_entry c) s o.
Proof. intros. apply rebound_ends. Qed.

Theorem rebound_checked : forall pick c d o,
  rebound_entry pick c d (before c) = Some o -> checked_run c o.
Proof.
  intros * Run. rewrite rebound_public_depth in Run. exact (SourceDepth c o d Run).
Qed.

Theorem rebound_from_stack : forall c im, check_caller c im (before c) = true ->
  forall pick, exists! o, ends (rebound_entry pick c) (before c) o /\ stack_exit c im o.
Proof.
  intros c im Check pick. destruct (execution_from_stack _ _ Check) as [All [_ Safe]].
  destruct (All Captured) as [o [Run Unique]]. exists o. split.
  - split; [apply rebound_public_ends; exact Run|exact (Safe _ (plan_is_checked Captured c o Run))].
  - intros u [Other _]. apply Unique. exact (proj1 (rebound_public_ends _ _ _ _) Other).
Qed.

Theorem rebound_observed : forall c im pick d o,
  check_caller c im (before c) = true ->
  rebound_entry pick c d (before c) = Some o ->
  stack_exit c im o /\ o <> Undefined /\ o <> Terminated /\
  forall other j, d <= j -> rebound_entry other c j (before c) = Some o.
Proof.
  intros * Check Run.
  pose proof (proj2 (proj2 (execution_from_stack _ _ Check)) _ (rebound_checked _ _ _ _ Run)) as Exit.
  pose proof (proj1 Exit) as [_ [_ [U [T _]]]].
  split; [exact Exit|]. split; [exact U|]. split; [exact T|].
  intros. eapply rebound_deeper; eassumption.
Qed.

Theorem rebound_publication : forall c im pick d t r p,
  check_caller c im (before c) = true ->
  rebound_entry pick c d (before c) = Some (Returned t r) ->
  verdict_of r = Publishes p ->
  publication c t r p /\ check_caller c im t = true /\
  forall u v q, checked_run c (Returned u v) -> verdict_of v = Publishes q -> r = v /\ p = q.
Proof.
  intros * Check Run Pub.
  exact (checked_publication _ _ _ _ _ Check (rebound_checked _ _ _ _ Run) Pub).
Qed.
