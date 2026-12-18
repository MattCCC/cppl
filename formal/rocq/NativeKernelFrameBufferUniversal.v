(* A matching Forall / ForallIntroduction pair from check.cpp. The input
   cells are distinct from the checker stacks by their values. After
   pushing the actual binder, run check_under on the two boxed bodies. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferContext NativeKernelFrameBufferCheck
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelPropositions
  NativeTypeAdmission NativeKernelCheckRefinement.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma proof_body : forall M z g T e,
  lookup z M = Some (Cell g (enc_evid (NEAllI T e))) ->
  fetch M (body_at z g) = Some (enc_evid e).
Proof.
  intros M z g T e L. unfold fetch, body_at, current. cbn [root version]. rewrite L.
  cbn [generation]. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma object_away : forall ds L G H pc pd pl pa V m z g c fs,
  proof_state ds L G H pc pd pl pa V m ->
  lookup z V = Some (Cell g (VObj c fs)) -> z <> pl /\ z <> pa.
Proof.
  intros ds L G H pc pd pl pa V m z g c fs [_ [_ [_ [_ [_ [[gl A] [[ga B] _]]]]]]] Given.
  unfold locals_value in A. unfold premises_value in B. split; intros ->; congruence.
Qed.

Theorem enter_universal : forall E ds L G H pc pd pl pa V m z g w h T Q e depth,
  proof_state ds L G H pc pd pl pa V m ->
  fits_storage E binders (length G) -> fits_storage E hypotheses (length H) ->
  lookup z V = Some (Cell g (enc_of_prop (PAll T Q))) ->
  lookup w V = Some (Cell h (enc_evid (NEAllI (encode_native_type T) e))) ->
  prop_fits (PAll T Q) -> fits_evid (NEAllI (encode_native_type T) e) ->
  depth <= max_term_depth L ->
  wp (external_source E binders 0 (binder_at 4 0))
    (fun s r => below (next s) (memory s) /\
      fetch (memory s) (body_at 4 0) = Some (enc_of_prop Q) /\
      exists es, copy_schedule E binders (length G) (length G) 5 (next s) es /\
        let policy := scheduled E (prefix_schedule m es) in
        wp (external_checker policy pl (binder_at z g))
          (fun u v => v = r /\ next u = m + length es /\
            together E s u (pushed_stacks pl pa T G H) /\
            wp (next_check policy pc pl pa (RLoc (body_at z g)) (RLoc (body_at w h)) pd (S depth))
              (fun t a => next u <= next t /\
                framed (memory u) pl pa (locals_value (T :: G)) (premises_value H) t /\
                checked_under ds L (T :: G) H Q e a)
              (fun t x => next u <= next t /\ disturbed (memory u) pl pa t /\ substitution_fails x) u)
          (fun _ _ => False) (State V m))
    (fun s d => memory s = binder_heap T Q G H /\
      exists es, copy_schedule E binders (length G) (length G) 5 (next s) es /\
        wp (external_checker (scheduled E (prefix_schedule m es)) pl (binder_at z g))
          (fun _ _ => False)
          (fun u x => u = State V (m + length es) /\ same_allocation (Some d) (Some x)) (State V m))
    (State (binder_heap T Q G H) 5).
Proof.
  intros E ds L G H pc pd pl pa V m z g w h T Q e depth State0 BL BA PropCell ProofCell
    [Fit Goal] [_ Evidence] Depth.
  destruct (object_away _ _ _ _ _ _ _ _ _ _ _ _ _ _ State0 PropCell) as [ZL ZA].
  pose proof (object_away _ _ _ _ _ _ _ _ _ _ _ _ _ _ State0 ProofCell) as AW.
  pose proof State0 as [_ [_ [_ [Limit _]]]].
  assert (Next : (Z.of_nat (S depth) < 4294967296)%Z) by lia.
  eapply wp_mono; [exact (push_binder E _ _ _ _ _ _ _ _ _ _ _ _ _ _ State0 BL BA PropCell ZL ZA Fit)| |].
  - intros s r [B [Live [es [Order Run]]]]. split; [exact B|]. split; [exact Live|].
    exists es. split; [exact Order|].
    eapply wp_mono; [exact (Run _ (prefix_covers _ _))| |intros ? ? []].
    intros [W l] v [Eq [Time [Both [Start [Keep [Body AP]]]]]].
    split; [exact Eq|]. split; [exact Time|]. split; [exact Both|].
    pose proof (still_given _ _ _ _ _ _ Keep (RLoc (body_at w h)) (enc_evid e) AW
      (proof_body _ _ _ _ _ ProofCell)) as ProofBody.
    exact (check_under_holds _ ds L (T :: G) H pc pl pa _ _ pd (S depth) Q e W l
      Start Body Goal AP ProofBody Evidence AW Next).
  - intros s d [Same [es [Order Run]]]. split; [exact Same|].
    exists es. split; [exact Order|]. exact (Run _ (prefix_covers _ _)).
Qed.
