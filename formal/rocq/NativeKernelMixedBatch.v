(* The interpreter validates all views, then executes each request
   at its own entry state. The proof assembles an entire trace without
   assuming individual successful returns or giving a depth bound. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage NativeKernelRequestBatch
  NativeKernelMixedCall NativeKernelBatchTrace.
Import ListNotations.
Local Open Scope nat_scope.

Definition mixed_end qs s events t :=
  exists k, forall d, k <= d -> checked_batch issue qs d s = Some (events,t).

Theorem checked_mixed_batch : forall qs s,
  (batch_valid s qs = true <-> exists events t, mixed_end qs s events t) /\
  (forall events t, mixed_end qs s events t ->
    record_batch issue s qs events t /\
    length events = length qs /\
    memory t = memory s /\ next s <= next t /\ Forall event_safe events /\
    (forall p, expired s p -> expired t p) /\
    (forall more u, mixed_end qs s more u -> events = more /\ t = u)).
Proof.
  intros qs s. split.
  - exact (checked_completion issue mixed_call qs s).
  - intros events t End. pose proof (batch_reconstruct issue mixed_call _ _ _ _ End) as Trace.
    pose proof (record_end issue _ _ _ _ Trace) as Done.
    destruct (batch_memory _ _ _ _ _ Trace) as [Store [Clock Safe]].
    split; [exact Trace|]. split.
    + destruct Done as [k D]. exact (batch_count _ _ _ _ _ _ (D k (le_n k))).
    + split; [exact Store|]. split; [exact Clock|]. split; [exact Safe|]. split.
      * intros. eapply batch_expired; eassumption.
      * intros more u Run. exact (unique_batch _ _ _ _ _ _ _ Done
          (record_end _ _ _ _ _ (batch_reconstruct issue mixed_call _ _ _ _ Run))).
Qed.
