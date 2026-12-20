(* Run different checked requests on one caller stack. Plans, local
   layouts, goals, evidence, arguments and failure policies may change.
   Keep the actual post-call clock even if allocation failed. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage NativeKernelRequestBatch NativeKernelBatchTrace NativeKernelBatchAgreement
  NativeKernelGroupedDispatch NativeKernelGroupedPublic.
Import ListNotations.
Local Open Scope nat_scope.

Lemma grouped_total : completes grouped_entry.
Proof.
  intros c im Check pick. destruct (grouped_stack_exit c im Check pick) as [o [Pair _]].
  now exists o.
Qed.

Lemma grouped_switch : forall qs (select : request dispatch_policy -> dispatch_policy) d s,
  run_batch grouped_entry (map (replace_choice select) qs) d s =
    run_batch grouped_entry qs d s.
Proof. intros. apply replace_run. intros. now rewrite !grouped_public_depth. Qed.

Theorem grouped_preflight : forall qs (select : request dispatch_policy -> dispatch_policy) d s,
  checked_batch grouped_entry (map (replace_choice select) qs) d s =
    checked_batch grouped_entry qs d s.
Proof. intros. apply replace_checked. intros. now rewrite !grouped_public_depth. Qed.

(* One bound and one trace work simultaneously for all replacement
   policies, even if each dispatch makes a fresh choice at each depth. *)
Theorem grouped_uniform : forall qs s, batch_valid s qs = true ->
  exists events t k, record_batch grouped_entry s qs events t /\
    forall select d, k <= d ->
    checked_batch grouped_entry (map (replace_choice select) qs) d s = Some (events,t).
Proof.
  intros qs s Valid.
  destruct (proj1 (checked_completion _ grouped_total qs s) Valid) as (events & t & k & All).
  exists events,t,k. split.
  - apply (batch_reconstruct _ grouped_total). now exists k.
  - intros. rewrite grouped_preflight. now apply All.
Qed.

Theorem grouped_replay : forall qs s events t,
  batch_end grouped_entry qs s events t ->
  forall select, batch_end grouped_entry (map (replace_choice select) qs) s events t.
Proof.
  intros qs s events t [k Run] select. exists k. intros d Le.
  rewrite grouped_switch. now apply Run.
Qed.
