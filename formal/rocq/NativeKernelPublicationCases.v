(* SOUND-001, SOUND-002. Run the captured checker before inspecting its
   result. An input image is admissible even for a rejected proof. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import Syntax Checker Certificate NativeExecution NativeCxxPlatform
  NativeCxxValue NativeCxxMachine NativeCxxLogic NativeCxxRepresentation NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation NativeKernelPlatforms NativeKernelImageStorage
  NativeKernelObservedInputs NativeKernelPublicStack NativeKernelPublicStackCases
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelSourceDispatch
  NativeKernelStackExecution NativeKernelPublicationStages NativeKernelPublicationEntry
  NativeKernelPublicationRetry KernelEntry NativeObligations.
Import ListNotations.
Local Open Scope nat_scope.

Definition byte_type := TInt 8 false.
Definition reflexive := PAll byte_type (PEq byte_type (Var 0) (Var 0)).
Definition example_request refuse (e : evid certificate) :=
  Call (example_platform refuse) true 0 (State [] 0) [] None empty_context
    (native_of_prop reflexive) (native_of_evid e) settings
    (RVal (enc_context [] None)) (RVal (enc_of_prop reflexive))
    (RVal (enc_evid (native_of_evid e))) (RVal (enc_limits settings)).
Definition quantified_request refuse := example_request refuse (EAllI byte_type ERefl).

Example admitted_request : forall refuse,
  exists im, entry_check (quantified_request refuse) im = true.
Proof.
  intro refuse. set (c := quantified_request refuse).
  assert (Fits : native (machine c) true kernel_underlying (stack_objects c (before c))).
  { apply laid_out_native. vm_compute. reflexivity. }
  destruct (proj2 (image_exact _ _ _ _) Fits) as [im Read].
  exists im. unfold entry_check. apply andb_true_iff. split;[|vm_compute;reflexivity].
  apply caller_exact. split;[exact I|]. split;[exact Read|].
  apply slots_exact. vm_compute. reflexivity.
Qed.

Definition public_result c :=
  match public_entry c 256 (before c) with
  | Some (Returned _ r) => verdict_of r
  | _ => NoVerdict
  end.

Lemma witnessed_stages : forall c im v,
  entry_check c im = true -> public_result c = Publishes v ->
  exists t r, ends (execute_from_bytes Captured c) (before c) (Returned t r) /\
    verdict_of r = Publishes v /\ staged_publication c t r v.
Proof.
  intros c im v Hit Publish.
  unfold public_result in Publish.
  destruct (public_entry c 256 (before c)) as [[t r| | |]|] eqn:Call;[|discriminate Publish..].
  pose proof (proj1 (finished_entry c _ (caller_supplied c im (proj1 (proj1 (andb_true_iff _ _) Hit)))
    256 Call)) as Stop.
  assert (End : ends (execute_from_bytes Captured c) (before c) (Returned t r)).
  { destruct Stop as [n Stop]. exists n. intros d Later. rewrite plan_exact. exact (Stop d Later). }
  exists t,r. split;[exact End|]. split;[exact Publish|].
  destruct (proj1 (proj2 (image_execution c im Hit Captured) _ End))
    as (_ & _ & _ & _ & _ & Result).
  exact (proj2 (proj2 (Result t r _ eq_refl Publish)) eq_refl).
Qed.

Example quantified_stages :
  let c := quantified_request false in
  run c = None /\ exists im t r v, entry_check c im = true /\
    ends (execute_from_bytes Captured c) (before c) (Returned t r) /\
    verdict_of r = Publishes v /\ staged_publication c t r v.
Proof.
  intro c. split;[vm_compute;reflexivity|].
  destruct (admitted_request false) as [im Hit].
  assert (Publish : public_result c = Publishes (enc_of_prop reflexive)) by (vm_compute;reflexivity).
  destruct (witnessed_stages _ _ _ Hit Publish) as (t & r & Done).
  exists im,t,r,(enc_of_prop reflexive). exact (conj Hit Done).
Qed.

Example refusal_unwinds :
  match public_entry (quantified_request true) 256 (State [] 0) with
  | Some (Raised t AllocationFailure) => memory t = []
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example wrong_evidence : public_result (example_request false ERefl) = Refuses.
Proof. vm_compute. reflexivity. Qed.

Example stale_image : forall C, entry_check (entry_call gnu_example true C 3 1) entry_image = false.
Proof. intro. vm_compute. reflexivity. Qed.

Example short_image : forall C, entry_check (entry_call gnu_example true C 4 1)
    (Image (tl little_fields) entry_blocks) = false.
Proof. intro. vm_compute. reflexivity. Qed.
