(* Identify what a published value at an index says about the original
   request. State clocks are local to each run and may differ. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage NativeKernelRequestBatch NativeKernelBatchTrace NativeKernelBatchBoundary.
Import ListNotations.
Local Open Scope nat_scope.

Section Batch.
Context {P : Type}.
Variable run : P -> call -> exec rv.


Definition publishes_at (events : list invocation) j r p :=
  exists c t, nth_error events j = Some (c,Returned t r) /\ verdict_of r = Publishes p.

Lemma recorded_publication : forall s qs events t j q r p,
  record_batch run s qs events t -> nth_error qs j = Some q -> publishes_at events j r p ->
  exists here u, nth_error events j = Some (at_store (input q) here, Returned u r) /\
    memory here = memory s /\ next s <= next here /\ next here <= next t /\
    publication (at_store (input q) here) u r p.
Proof.
  intros * Trace Index (c & u & Read & Verdict).
  destruct (batch_event run _ _ _ _ _ _ Trace Index)
    as (here & o & Found & Mem & Lo & Hi & _ & _ & Safe & _).
  rewrite Read in Found. injection Found as -> <-.
  destruct Safe as (_ & _ & _ & _ & _ & _ & Accepted & _).
  exists here,u. split; [exact Read|]. split; [exact Mem|]. split; [exact Lo|].
  split; [exact Hi|]. exact (Accepted _ _ _ eq_refl Verdict).
Qed.

Theorem returned_request : forall s qs events t j q r p,
  record_batch run s qs events t -> nth_error qs j = Some q -> publishes_at events j r p ->
  r = acceptance_value (input q) /\ p = enc_prop (goal (input q)).
Proof.
  intros * Trace Index Pub.
  destruct (recorded_publication _ _ _ _ _ _ _ _ Trace Index Pub)
    as (here & u & _ & _ & _ & _ & _ & R & V & _).
  exact (conj R V).
Qed.

Theorem published_position : forall s qs events t j r p,
  record_batch run s qs events t -> publishes_at events j r p ->
  exists q, nth_error qs j = Some q /\ r = acceptance_value (input q) /\
    p = enc_prop (goal (input q)).
Proof.
  intros * Trace Pub.
  destruct (nth_error qs j) as [q|] eqn:Index.
  - exists q. split; [reflexivity|]. exact (returned_request _ _ _ _ _ _ _ _ Trace Index Pub).
  - apply nth_error_None in Index.
    destruct Pub as (c & u & Read & _).
    rewrite <- (records_length run _ _ _ _ Trace) in Index.
    apply nth_error_None in Index. congruence.
Qed.

End Batch.

(* Both schedules must publish. Resource refusal on one run carries
   no equality claim. An acceptance also carries the context revision. *)
Lemma acceptance_identity : forall c d,
  acceptance_value c = acceptance_value d <->
  enc_prop (goal c) = enc_prop (goal d) /\ revision c = revision d.
Proof.
  intros c d. unfold acceptance_value.
  generalize (enc_prop (goal c)) (enc_prop (goal d)) (revision c) (revision d).
  intros p q r s. split.
  - intros H. injection H as G R. split; assumption.
  - intros [G R]. now rewrite G,R.
Qed.

Theorem batch_revision_agreement : forall P Q (run : P -> call -> exec rv)
  (other : Q -> call -> exec rv) s a xs t u b ys v i j q k r p r' p',
  record_batch run s a xs t -> record_batch other u b ys v ->
  nth_error a i = Some q -> nth_error b j = Some k ->
  publishes_at xs i r p -> publishes_at ys j r' p' ->
  (r = r' <-> p = p' /\ revision (input q) = revision (input k)).
Proof.
  intros * First Last I J X Y.
  destruct (returned_request run _ _ _ _ _ _ _ _ First I X) as [-> ->].
  destruct (returned_request other _ _ _ _ _ _ _ _ Last J Y) as [-> ->].
  apply acceptance_identity.
Qed.

Theorem batch_same_goal : forall P Q (run : P -> call -> exec rv)
  (other : Q -> call -> exec rv) s a xs t u b ys v i j q k r p r' p',
  record_batch run s a xs t -> record_batch other u b ys v ->
  nth_error a i = Some q -> nth_error b j = Some k ->
  goal (input q) = goal (input k) -> revision (input q) = revision (input k) ->
  publishes_at xs i r p -> publishes_at ys j r' p' -> r = r' /\ p = p'.
Proof.
  intros * First Last I J Goal Rev X Y.
  destruct (returned_request run _ _ _ _ _ _ _ _ First I X) as [-> ->].
  destruct (returned_request other _ _ _ _ _ _ _ _ Last J Y) as [-> ->].
  split; [apply acceptance_identity; split; [now rewrite Goal|exact Rev]|now rewrite Goal].
Qed.
