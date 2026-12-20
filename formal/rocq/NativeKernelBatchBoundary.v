(* Cut a completed trace at a request boundary. The intermediate
   clock belongs to the prefix, including a possible exceptional exit. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage NativeKernelRequestBatch NativeKernelBatchTrace.
Import ListNotations.
Local Open Scope nat_scope.

Section Batch.
Context {P : Type}.
Variable run : P -> call -> exec rv.

Lemma records_join : forall s a xs m b ys t,
  record_batch run s a xs m -> record_batch run m b ys t ->
  record_batch run s (a ++ b) (xs ++ ys) t.
Proof.
  intros * First. induction First; intros Last; cbn [app].
  - exact Last.
  - econstructor; eauto.
Qed.

Lemma records_cut : forall a b s events t,
  record_batch run s (a ++ b) events t ->
  exists xs m ys, events = xs ++ ys /\
    record_batch run s a xs m /\ record_batch run m b ys t.
Proof.
  induction a as [|q a IH]; intros b s events t Run.
  - exists [],s,events. split; [reflexivity|]. split; [constructor|exact Run].
  - cbn [app] in Run. inversion Run as [|s' q' o qs rest t' Ready End Exit Tail]; subst.
    destruct (IH _ _ _ _ Tail) as (xs & m & ys & -> & Prefix & Suffix).
    exists ((at_store (input q) s,o)::xs),m,ys.
    split; [reflexivity|]. split; [econstructor; eauto|exact Suffix].
Qed.

Lemma records_length : forall s qs events t,
  record_batch run s qs events t -> length events = length qs.
Proof. intros * Trace. induction Trace; cbn; congruence. Qed.

Theorem records_boundary : forall s a b events t,
  record_batch run s (a ++ b) events t ->
  exists! m, record_batch run s a (firstn (length a) events) m /\
             record_batch run m b (skipn (length a) events) t.
Proof.
  intros * Run. destruct (records_cut _ _ _ _ _ Run) as (xs & m & ys & -> & L & R).
  rewrite <- (records_length _ _ _ _ L), firstn_app, skipn_app,
          Nat.sub_diag, firstn_all, skipn_all. cbn. rewrite app_nil_r.
  exists m. split; [exact (conj L R)|].
  intros u [Pre _]. exact (proj2 (unique_batch run _ _ _ _ _ _
    (record_end run _ _ _ _ L) (record_end run _ _ _ _ Pre))).
Qed.

Theorem records_boundary_storage : forall s a b events t m,
  record_batch run s a (firstn (length a) events) m ->
  record_batch run m b (skipn (length a) events) t ->
  memory m = memory s /\ memory t = memory m /\
  next s <= next m /\ next m <= next t /\
  (forall p, expired s p -> expired m p) /\
  (forall p, expired m p -> expired t p).
Proof.
  intros * Pre Post.
  destruct (batch_memory run _ _ _ _ Pre) as [A [B _]].
  destruct (batch_memory run _ _ _ _ Post) as [C [D _]].
  split; [exact A|]. split; [exact C|]. split; [exact B|]. split; [exact D|].
  split; intros; eapply batch_expired; eassumption.
Qed.

End Batch.
