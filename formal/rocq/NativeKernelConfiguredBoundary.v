From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage NativeKernelRequestBatch
  NativeKernelMixedCall NativeKernelBatchTrace NativeKernelConfiguredStack NativeKernelConfiguredBatch NativeKernelBatchBoundary.
Import ListNotations.
Local Open Scope nat_scope.

(* The outer check validates even the suffix in the initial store.
   A suffix valid only after the prefix cannot justify this check. *)
Lemma valid_append : forall P s (a b : list (request P)),
  batch_valid s (a ++ b) = true <-> batch_valid s a = true /\ batch_valid s b = true.
Proof. intros. rewrite !batch_exact. apply Forall_app. Qed.

Theorem dispatch_join : forall a b s xs m ys t,
  batch_valid s b = true -> dispatch_end a s xs m -> dispatch_end b m ys t ->
  dispatch_end (a ++ b) s (xs ++ ys) t.
Proof.
  intros * Valid Pre Post. apply dispatch_recorded in Pre as [A First].
  apply dispatch_recorded in Post as [_ Last].
  apply dispatch_recorded. split.
  - apply valid_append. now split.
  - eapply records_join; eassumption.
Qed.

Theorem dispatch_cut : forall a b s events t,
  dispatch_end (a ++ b) s events t ->
  batch_valid s b = true /\
  exists! m, dispatch_end a s (firstn (length a) events) m /\
    dispatch_end b m (skipn (length a) events) t.
Proof.
  intros * Run. apply dispatch_recorded in Run as [Valid Trace].
  apply valid_append in Valid as [A B]. split; [exact B|].
  destruct (records_boundary dispatch _ _ _ _ _ Trace) as [m [[L R] Only]].
  destruct (batch_memory dispatch _ _ _ _ L) as [Same [Clock _]].
  exists m. split.
  - split; apply dispatch_recorded; [exact (conj A L)|].
    split; [apply batch_exact|exact R]. eapply batch_later; [exact Same|exact Clock|].
    now apply batch_exact.
  - intros u [Pre Post]. apply Only. apply dispatch_recorded in Pre as [_ X].
    apply dispatch_recorded in Post as [_ Y]. exact (conj X Y).
Qed.
