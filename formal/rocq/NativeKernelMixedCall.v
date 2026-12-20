(* A plan may execute the captured entry, the system schedule, or
   the schedule with normalization. The guarantee is at completion,
   since a finite interpreter depth may still report no result. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage NativeKernelNormalPublication NativeKernelLivePublication.
Import ListNotations.
Local Open Scope nat_scope.

Inductive mode :=
| Standard (plan : call_plan)
| Normalized (plan : schedule).

Definition issue which c :=
  match which with
  | Standard plan => execute plan c
  | Normalized plan => normal_check plan c
  end.

Lemma normalization_exit : forall c im plan o,
  check_caller c im (before c) = true ->
  normal_end plan c o -> stack_exit c im o.
Proof.
  intros c im plan o Check Done.
  destruct (proj2 (normal_execution _ _ Check plan) _ Done) as [Safe [U T]].
  pose proof (proj1 (proj1 (caller_exact c im) Check)) as L.
  pose proof (caller_supplied _ _ Check) as Supplied.
  assert (Kept : caller_intact c (exit_state (before c) o) /\
                 next (before c) <= next (exit_state (before c) o)).
  { destruct o; try contradiction; exact (conj (proj1 Safe) (proj1 (proj2 Safe))). }
  destruct Kept as [Keep Clock]. pose proof (proj1 Keep) as Same.
  split.
  - split; [exact L|]. split; [exact Safe|]. split; [exact U|]. split; [exact T|].
    split; [exact Keep|]. split; [intros p; now rewrite Same|]. split.
    + intros t r p -> V. exact (proj1 (normal_publication _ _ _ _ _ _ Check Done V)).
    + intros d t e Run. exact (proj2 (proj2 (finished_entry _ _ Supplied _ Run)) t e eq_refl).
  - split; [exact (same_store _ _ L Same Clock)|]. split; [exact Same|].
    exact (check_after_clock _ _ _ _ Check Same Clock).
Qed.

Theorem mixed_call : forall c im, check_caller c im (before c) = true ->
  forall which, exists o, ends (issue which c) (before c) o /\ stack_exit c im o.
Proof.
  intros c im Check [plan|plan].
  - destruct (execution_from_stack _ _ Check) as [Run [_ Safe]].
    destruct (Run plan) as [o [End _]]. exists o. split; [exact End|].
    exact (Safe o (plan_is_checked plan c o End)).
  - destruct (proj1 (normal_execution _ _ Check plan)) as [o [End _]].
    exists o. split; [exact End|]. exact (normalization_exit _ _ _ _ Check End).
Qed.
