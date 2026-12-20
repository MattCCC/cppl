From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxRepresentation NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelSubscriptAllocation NativeKernelRequestService NativeKernelRequestTrace NativeKernelConsultations NativeKernelConsultedPrefix NativeKernelCopyPolicy NativeKernelPolicyAnswers.
Import ListNotations.

(* For an empty unique box, the failure raised after successful
   acquisition must be distinguished from a refusal during acquisition. *)
Lemma serve_not_box : forall E op i ds,
  serve E op i ds <> Some InvalidBoxFailure.
Proof.
  intros * Failed. assert (storage_failure InvalidBoxFailure = true) by
    (eapply serve_kind; exact Failed). discriminate.
Qed.

Lemma acquire_service_injective : forall E F ds d s,
  acquire E ds d s = acquire F ds d s ->
  serve E (next s) 0 ds = serve F (next s) 0 ds.
Proof.
  intros. unfold acquire in H. destruct (serve E _ _ _), (serve F _ _ _); congruence.
Qed.

Lemma copy_service_injective : forall E F v d s,
  copy E v d s = copy F v d s ->
  serve E (next s) 0 (copy_requests v) = serve F (next s) 0 (copy_requests v).
Proof.
  intros E F v d s. unfold copy, copy_requests. destruct (copying v).
  - destruct (owns_storage v); [|reflexivity]. unfold chain, acquire, ret.
    destruct (serve E _ _ _), (serve F _ _ _); congruence.
  - unfold chain, acquire, raise.
    pose proof (serve_not_box E (next s) 0 (copy_needs v)).
    pose proof (serve_not_box F (next s) 0 (copy_needs v)).
    destruct (serve E _ _ _), (serve F _ _ _); congruence.
  - reflexivity.
Qed.

Lemma obtain_service_injective : forall E F r d s,
  obtain E r d s = obtain F r d s ->
  serve E (next s) 0 (obtain_requests s r) = serve F (next s) 0 (obtain_requests s r).
Proof.
  intros E F [v|p|p] d s; try reflexivity.
  unfold obtain, obtain_requests, chain, load.
  destruct (fetch (memory s) p) as [v|]; [destruct v|]; try reflexivity;
    apply copy_service_injective.
Qed.

Theorem acquire_trace_exact : forall E ds d s deny,
  agrees_on E (next s) 0 ds deny <->
    acquire (allocation_policy E deny) ds d s = acquire E ds d s /\
    consultations (allocation_policy E deny) (next s) 0 ds = consultations E (next s) 0 ds.
Proof.
  intros. split.
  - intros Agree. split; [now apply policy_acquire|exact (proj2 (consulted_policy _ _ _ _ _ Agree))].
  - intros [Exit Trace]. apply policy_trace_exact.
    exact (conj (acquire_service_injective _ _ _ _ _ Exit) Trace).
Qed.

Theorem copy_trace_exact : forall E v d s deny,
  let ds := copy_requests v in
  agrees_on E (next s) 0 ds deny <->
    copy (allocation_policy E deny) v d s = copy E v d s /\
    consultations (allocation_policy E deny) (next s) 0 ds = consultations E (next s) 0 ds.
Proof.
  cbv zeta. intros. split.
  - intros Agree. split; [now apply policy_copy|exact (proj2 (consulted_policy _ _ _ _ _ Agree))].
  - intros [Exit Trace]. apply policy_trace_exact.
    exact (conj (copy_service_injective _ _ _ _ _ Exit) Trace).
Qed.

Theorem obtain_trace_exact : forall E r d s deny,
  let ds := obtain_requests s r in
  agrees_on E (next s) 0 ds deny <->
    obtain (allocation_policy E deny) r d s = obtain E r d s /\
    consultations (allocation_policy E deny) (next s) 0 ds = consultations E (next s) 0 ds.
Proof.
  cbv zeta. intros. split.
  - intros Agree. split; [now apply policy_obtain|exact (proj2 (consulted_policy _ _ _ _ _ Agree))].
  - intros [Exit Trace]. apply policy_trace_exact.
    exact (conj (obtain_service_injective _ _ _ _ _ Exit) Trace).
Qed.
