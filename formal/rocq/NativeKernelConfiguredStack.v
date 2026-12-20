From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage NativeKernelNormalPublication NativeKernelLivePublication
  NativeKernelMixedCall NativeKernelConfiguredEntry NativeKernelNormalizerWrapper.
Import ListNotations.
Local Open Scope nat_scope.

(* Each checked invocation can use a different normalizer and schedule.
   The API certificate is proof-only and carries no caller state. *)
Record configuration := {
  engine : schedule -> platform -> list rv -> exec rv;
  valid_engine : forall s, normalization_api (engine s);
  requested : schedule
}.

Lemma configured_stack_exit : forall c im cfg o,
  check_caller c im (before c) = true ->
  configured_end (engine cfg) (requested cfg) c o -> stack_exit c im o.
Proof.
  intros c im cfg o Check Done.
  destruct (proj2 (configured_execution _ _ _ (valid_engine cfg) Check (requested cfg)) _ Done) as [Safe [U T]].
  pose proof (proj1 (proj1 (caller_exact c im) Check)) as L.
  pose proof (caller_supplied _ _ Check) as Supplied.
  assert (Kept : caller_intact c (exit_state (before c) o) /\
                 next (before c) <= next (exit_state (before c) o)).
  { destruct o; try contradiction; exact (conj (proj1 Safe) (proj1 (proj2 Safe))). }
  destruct Kept as [Keep Clock]. pose proof (proj1 Keep) as Same.
  split.
  - split; [exact L|]. split; [exact Safe|]. split; [exact U|]. split; [exact T|].
    split; [exact Keep|]. split; [intros p; now rewrite Same|]. split.
    + intros t r p -> V. exact (proj1 (configured_acceptance _ _ _ _ _ _ _ (valid_engine cfg) Check Done V)).
    + intros d t e Run. exact (proj2 (proj2 (finished_entry _ _ Supplied _ Run)) t e eq_refl).
  - split; [exact (same_store _ _ L Same Clock)|]. split; [exact Same|].
    exact (check_after_clock _ _ _ _ Check Same Clock).
Qed.

Definition dispatch (policy : mode + configuration) c :=
  match policy with
  | inl which => issue which c
  | inr cfg => configured_check (engine cfg) (requested cfg) c
  end.

Theorem dispatch_total : forall c im, check_caller c im (before c) = true ->
  forall policy, exists o, ends (dispatch policy c) (before c) o /\ stack_exit c im o.
Proof.
  intros c im Check [which|cfg].
  - exact (mixed_call c im Check which).
  - destruct (proj1 (configured_execution _ _ _ (valid_engine cfg) Check (requested cfg)))
      as [o [End _]].
    exists o. split; [exact End|exact (configured_stack_exit _ _ cfg _ Check End)].
Qed.
