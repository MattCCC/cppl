(* Replace the schedule at every request. Neither the underlying input
   nor the validation image may be changed by this operation. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage NativeKernelRequestBatch NativeKernelBatchTrace NativeKernelBatchBoundary NativeKernelBatchPublication.
Import ListNotations.
Local Open Scope nat_scope.

Section Change.
Context {P Q : Type}.
Variable select : request P -> Q.

Definition reschedule q := Request (input q) (layout q) (select q).

Lemma reschedule_ready : forall s q, ready s (reschedule q) <-> ready s q.
Proof. reflexivity. Qed.

Theorem reschedule_check : forall s qs,
  batch_valid s (map reschedule qs) = batch_valid s qs.
Proof.
  intros s qs. unfold batch_valid.
  induction qs as [|q qs IH]; cbn [map forallb]; [reflexivity|now rewrite IH].
Qed.

Theorem reschedule_read : forall qs i q, nth_error qs i = Some q ->
  nth_error (map reschedule qs) i = Some (reschedule q).
Proof. intros * Index. now rewrite nth_error_map, Index. Qed.

Variable run : P -> call -> exec rv.
Variable other : Q -> call -> exec rv.

Definition rescheduled_end qs s events t :=
  exists k, forall d, k <= d -> checked_batch other (map reschedule qs) d s = Some (events,t).

Theorem reschedule_refusal : forall qs s, batch_valid s qs = false ->
  forall d, checked_batch other (map reschedule qs) d s = None.
Proof. intros * Invalid d. unfold checked_batch. now rewrite reschedule_check, Invalid. Qed.

Theorem reschedule_total : completes other -> forall qs s,
  batch_valid s qs = true <-> exists! result, rescheduled_end qs s (fst result) (snd result).
Proof.
  intros Total qs s. rewrite <- reschedule_check. split.
  - intros Valid. destruct (proj1 (checked_completion other Total _ _) Valid) as (xs & t & Run).
    exists (xs,t). split; [exact Run|]. intros [ys u] Next.
    destruct (unique_batch other _ _ _ _ _ _
      (record_end other _ _ _ _ (batch_reconstruct other Total _ _ _ _ Run))
      (record_end other _ _ _ _ (batch_reconstruct other Total _ _ _ _ Next))) as [-> ->].
    reflexivity.
  - intros [[xs t] [Run _]]. apply (proj2 (checked_completion other Total _ _)). now exists xs,t.
Qed.

Theorem reschedule_publication : forall s qs xs t u ys v i r p r' p',
  record_batch run s qs xs t -> record_batch other u (map reschedule qs) ys v ->
  publishes_at xs i r p -> publishes_at ys i r' p' -> r = r' /\ p = p'.
Proof.
  intros * Left Right X Y.
  destruct (published_position run _ _ _ _ _ _ _ Left X) as (q & Index & R & V).
  destruct (returned_request other _ _ _ _ _ _ _ _ Right (reschedule_read _ _ _ Index) Y)
    as [R' V']. now rewrite R, V, R', V'.
Qed.

End Change.
