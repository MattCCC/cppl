(* A publication policy for the real replay document and inventory types.
   Relative claims remain conditional on their exact listed premises;
   a trusted claim is never presented as a theorem of the checker. *)
From Stdlib Require Import List Bool String.
From CppL Require Import Syntax Semantics Linear Checker KernelFuel EvidenceReplay ReplayExecution ReplayInventory.
Import ListNotations.
Local Open Scope list_scope.

Definition proved_claim (claim : inventory_claim) : Prop :=
  match claim with InventoryClaim _ _ _ trusted => trusted = None end.
Definition unconditional_claim (claim : inventory_claim) : Prop :=
  match claim with InventoryClaim _ ps _ trusted => ps = [] /\ trusted = None end.
Definition proof_bearing (claim : inventory_claim) : bool :=
  match claim with InventoryClaim _ _ _ trusted => match trusted with None => true | Some _ => false end end.
Definition proof_only_inventory (expected : replay_document) : bool :=
  forallb proof_bearing (inventory_of_document expected).
Definition replay_proof_only expected actual : option (list replay_status) :=
  if proof_only_inventory expected then replay_bound_inventory expected actual else None.
Theorem replay_proof_only_exact : forall expected actual results,
  replay_proof_only expected actual = Some results <->
  proof_only_inventory expected = true /\ replay_bound_inventory expected actual = Some results.
Proof.
  intros expected actual results. unfold replay_proof_only.
  destruct (proof_only_inventory expected) eqn:E.
  - split; [intro H; split; [reflexivity|exact H]|intros [_ H]; exact H].
  - split; [discriminate|intros [H _]; discriminate].
Qed.
Theorem proof_only_excludes_trust : forall expected i name ps P subject,
  proof_only_inventory expected = true ->
  nth_error (inventory_of_document expected) i = Some (InventoryClaim name ps P (Some subject)) -> False.
Proof.
  intros expected i name ps P subject Gate At. unfold proof_only_inventory in Gate.
  rewrite forallb_forall in Gate.
  assert (Member : In (InventoryClaim name ps P (Some subject)) (inventory_of_document expected)) by (eapply nth_error_In; eauto).
  specialize (Gate (InventoryClaim name ps P (Some subject)) Member).
  discriminate.
Qed.
Section Meaning.
Context (C : context) (M : model C).
Definition claim_holds (claim : inventory_claim) : Prop :=
  match claim with InventoryClaim _ ps P trusted =>
    trusted = None /\
    (Forall (fun premise => holds (m_carrier C M) (m_interp C M) [] (snd premise)) ps ->
     holds (m_carrier C M) (m_interp C M) [] P) end.
Theorem replay_proof_only_claims : forall expected k c ds os results,
  replay_execution_prepare k c ds = Some C ->
  replay_proof_only expected (ReplayDocument k c ds os) = Some results ->
  Forall claim_holds (inventory_of_document expected).
Proof.
  intros expected k c ds os results Prepare Run.
  apply replay_proof_only_exact in Run as [Gate Replay].
  apply Forall_forall. intros [name ps P trusted] Included.
  apply In_nth_error in Included as [i At].
  destruct trusted.
  - exfalso. eapply proof_only_excludes_trust; eauto.
  - cbn [claim_holds]. split; [reflexivity|]. intros Premises.
    eapply replay_bound_inventory_claim_sound; eauto.
Qed.
Theorem replay_unconditional_publication : forall expected k c ds os results i name P,
  replay_execution_prepare k c ds = Some C ->
  replay_bound_inventory expected (ReplayDocument k c ds os) = Some results ->
  nth_error (inventory_of_document expected) i = Some (InventoryClaim name [] P None) ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof. intros. eapply replay_bound_inventory_claim_sound; [eassumption|eassumption|eassumption|constructor]. Qed.
End Meaning.
