From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage NativeKernelRequestBatch
  NativeKernelMixedCall NativeKernelBatchTrace NativeKernelConfiguredStack.
Import ListNotations.
Local Open Scope nat_scope.

Definition dispatch_end qs s events t :=
  exists k, forall d, k <= d -> checked_batch dispatch qs d s = Some (events,t).

Theorem dispatch_completion : forall qs s,
  (batch_valid s qs = true <-> exists events t, dispatch_end qs s events t) /\
  (forall events t, dispatch_end qs s events t ->
    record_batch dispatch s qs events t /\
    length events = length qs /\
    memory t = memory s /\ next s <= next t /\ Forall event_safe events /\
    (forall p, expired s p -> expired t p) /\
    (forall more u, dispatch_end qs s more u -> events = more /\ t = u)).
Proof.
  intros qs s. split.
  - exact (checked_completion dispatch dispatch_total qs s).
  - intros events t End. pose proof (batch_reconstruct dispatch dispatch_total _ _ _ _ End) as Trace.
    pose proof (record_end dispatch _ _ _ _ Trace) as Done.
    destruct (batch_memory _ _ _ _ _ Trace) as [Store [Clock Safe]].
    split; [exact Trace|]. split.
    + destruct Done as [k D]. exact (batch_count _ _ _ _ _ _ (D k (le_n k))).
    + split; [exact Store|]. split; [exact Clock|]. split; [exact Safe|]. split.
      * intros. eapply batch_expired; eassumption.
      * intros more u Run. exact (unique_batch _ _ _ _ _ _ _ Done
          (record_end _ _ _ _ _ (batch_reconstruct dispatch dispatch_total _ _ _ _ Run))).
Qed.

Theorem dispatch_event : forall qs s events t j q,
  dispatch_end qs s events t -> nth_error qs j = Some q ->
  exists here o, nth_error events j = Some (at_store (input q) here,o) /\
    memory here = memory s /\ next s <= next here /\ next here <= next t /\
    ready here q /\ request_end dispatch here q o /\
    stack_exit (at_store (input q) here) (layout q) o.
Proof.
  intros * Run Index.
  exact (batch_event dispatch _ _ _ _ _ _ (proj1 (proj2 (dispatch_completion _ _) _ _ Run)) Index).
Qed.

Theorem dispatch_recorded : forall qs s events t,
  dispatch_end qs s events t <-> batch_valid s qs = true /\ record_batch dispatch s qs events t.
Proof.
  intros. split.
  - intros Run. split.
    + apply (proj2 (proj1 (dispatch_completion _ _))). now exists events,t.
    + exact (proj1 (proj2 (dispatch_completion _ _) _ _ Run)).
  - intros [Valid Trace]. destruct (record_end dispatch _ _ _ _ Trace) as [k Run].
    exists k. intros d Large. unfold checked_batch. rewrite Valid. now apply Run.
Qed.
