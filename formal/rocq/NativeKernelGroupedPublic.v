From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxOperandSelection NativeKernelEncoding NativeKernelObjects KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelInterleavedGuards NativeKernelSystemFrame
  NativeKernelUniversalPublication NativeKernelLivePublication NativeKernelCallerLifetime
  NativeKernelArgumentOwners NativeKernelObservedInputs NativeKernelImageStorage
  NativeKernelMemoryEntry NativeKernelPublicHistory NativeKernelSystemPublication
  NativeKernelPublicStack NativeKernelStackExecution NativeKernelRecursiveBindings NativeKernelDepth NativeKernelGroupedDispatch NativeKernelReboundPublic.
Import ListNotations.
Local Open Scope nat_scope.

Definition grouped_entry pick c := grouped_kernel pick (machine c) entry_point
  [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Theorem grouped_public_depth : forall pick c d s,
  grouped_entry pick c d s = public_entry c d s.
Proof. intros. apply grouped_exact. Qed.

Theorem grouped_matches_rebound : forall mixed direct c d s,
  grouped_entry mixed c d s = rebound_entry direct c d s.
Proof. intros. rewrite grouped_public_depth. symmetry. apply rebound_public_depth. Qed.

Theorem grouped_public_ends : forall pick c s o,
  ends (grouped_entry pick c) s o <-> ends (public_entry c) s o.
Proof. intros. apply grouped_ends. Qed.

Theorem grouped_stack_exit : forall c im, check_caller c im (before c) = true ->
  forall pick, exists! o, ends (grouped_entry pick c) (before c) o /\ stack_exit c im o.
Proof.
  intros c im Check pick. destruct (execution_from_stack _ _ Check) as [All [_ Safe]].
  destruct (All Captured) as [o [Run Unique]]. exists o. split.
  - split; [apply grouped_public_ends; exact Run|exact (Safe _ (plan_is_checked Captured c o Run))].
  - intros u [Other _]. apply Unique. exact (proj1 (grouped_public_ends _ _ _ _) Other).
Qed.

Theorem grouped_publication : forall c im pick d t r p,
  check_caller c im (before c) = true ->
  grouped_entry pick c d (before c) = Some (Returned t r) ->
  verdict_of r = Publishes p ->
  publication c t r p /\ check_caller c im t = true /\
  forall other j u v q, grouped_entry other c j (before c) = Some (Returned u v) ->
    verdict_of v = Publishes q -> t = u /\ r = v /\ p = q.
Proof.
  intros * Check Run Pub. rewrite grouped_public_depth in Run.
  destruct (checked_publication _ _ _ _ _ Check (SourceDepth c _ d Run) Pub)
    as [Published [Reusable _]].
  split; [exact Published|]. split; [exact Reusable|].
  intros * Again Verdict. rewrite grouped_public_depth in Again.
  pose proof (kernel_deeper _ _ _ _ d (d+j) _ ltac:(lia) Run) as R.
  pose proof (kernel_deeper _ _ _ _ j (d+j) _ ltac:(lia) Again) as S.
  rewrite R in S. injection S as <- <-. split; [reflexivity|]. split; [reflexivity|congruence].
Qed.
