From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Certificate Checker Linear KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferCheck NativeKernelEvidence
  NativeKernelPropositions NativeKernelCheckRefinement NativeKernelFrameBufferNested NativeKernelFrameBufferStart
  NativeKernelFrameBufferValidation NativeKernelFrameBufferPrefix NativeKernelRepresentation
  NativeKernelDepth KernelEntry NativeObligations NativeKernelSoundness NativeKernelAcceptance
  NativeKernelFrameBufferPublication NativeKernelFrameBufferPasses NativeKernelFrameBufferReuse NativeKernelFrameBufferSecond
  NativeKernelFrameBufferJoined NativeKernelAllocationAgreement NativeKernelFrameBufferChoice NativeKernelFrameBufferPolicy
  NativeKernelLogic NativeKernelValidation NativeKernelValidationSpace NativeKernelValidationPeak
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace NativeKernelPublicFrames NativeCxxAllocationAgreement
  NativeKernelPublicReuse.
From CppL Require Import NativeKernelBufferPointers NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident NativeKernelBufferAccess NativeKernelBufferMapped NativeKernelBufferLedger.
From CppL Require Import NativeKernelBufferStacks NativeKernelBufferStackAccess NativeKernelBufferProjection NativeKernelStackBacking.
From CppL Require Import NativeKernelStackImage NativeKernelBufferStackRoom.
From CppL Require Import NativeKernelStackRetention NativeKernelStackUnwind NativeKernelPublicCapacity.
From CppL Require Import NativeKernelStackCheckpoint NativeKernelStackReturn.
From CppL Require Import NativeKernelStackNested.
From CppL Require Import NativeKernelStackSecond NativeKernelStackValidation NativeKernelStackReused NativeKernelStackPolicy.
From CppL Require Import NativeKernelStackPublication NativeKernelAllocationReplay NativeKernelUniversalPublication NativeKernelArgumentOwners NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelLivePublication NativeKernelMemoryEntry.
From CppL Require Import NativeCxxRepresentation.
From CppL Require Import NativeKernelStackGuards.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.



(* The compatible context is quantified inside the conclusion. In
   particular the caller has no obligation to instantiate it for us. *)
Definition replay_truth c P k :=
  forall C, context_of (definitions c) C ->
    (exists l, forall l', l <= l' ->
      kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
    forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.

Definition guarded_acceptance c v :=
  public_execution c /\
  fits_storage (machine c) binders (binder_peak (goal c)) /\
  exists P k ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\ evidence c = KernelEntry.native_of_evid k /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    physical_policy (machine c) (definitions c) (revision c) (limits c) ts Q e /\
    physical_handoff c ts Q e /\ replay_truth c P k.

Theorem guards_to_truth : forall c v,
  public_execution c -> acceptance_inputs c v -> guarded_acceptance c v.
Proof.
  intros * Trace (P & k & Value & Goal & Supported & Decode & Good & Checked).
  destruct (peel P (evidence c) (S (max_term_depth (limits c)))) as [[ts Q] e] eqn:Prefix.
  destruct (peel_exact _ _ _ _ _ _ Prefix) as (Eq & Ev & Types & Depth).
  split;[exact Trace|].
  pose proof Goal as Full. rewrite Eq in Full, Supported.
  destruct (entry_handoff check_under_holds c ts Q e Trace Full Ev Supported Depth) as [Bound Use].
  split;[exact Bound|]. exists P,k,ts,Q,e. split;[exact Value|]. split;[exact Goal|].
  split;[rewrite <- evidence_entry; symmetry; exact (encoded_evid _ _ Decode)|].
  split;[exact Prefix|]. split;[exact Eq|]. split;[exact Ev|]. split.
  - destruct Supported as (Ctx & Lim & Max & Fit & ProofTerm).
    rewrite Ev in ProofTerm.
    exact (one_policy_storage _ _ _ _ _ _ _
      (replay_policy (validate_spec type_of_ok describe_kind_holds) check_under_holds
        (machine c) _ (revision c) _ ts Q e Ctx Lim Max Fit ProofTerm Types Depth)).
  - split;[exact (handoff_storage _ _ _ _ Use)|].
    intros C Compatible. pose proof (checked_in_context _ _ _ _ Good Checked C Compatible) as Test.
    split;[exact Test|]. destruct Test as [fuel Enough].
    intros M. eapply kernel_check_at_normal_sound;
      [exact check_certificate_sound|exact (Enough fuel (le_n fuel))].
Qed.

Definition replayed_acceptance c after r v f :=
  wp (entry_on c f)
    (fun t a => t = after /\ a = r /\ caller_intact c t /\ guarded_acceptance (scheduled_call c f) v)
    (fun t x => caller_intact c t /\ only_allocation x /\ failure_of (scheduled (machine c) f) x)
    (before c).

Theorem guarded_replay : forall c after r v,
  supplied c -> ends (public_entry c) (before c) (Returned after r) ->
  verdict_of r = Publishes v ->
  guarded_acceptance c v /\ forall f, replayed_acceptance c after r v f.
Proof.
  intros * Call Run Pub. destruct (returned_guards _ _ _ _ Call Run Pub) as [Trace Inputs].
  split;[exact (guards_to_truth _ _ Trace Inputs)|]. intros f.
  destruct (resupplied_execution _ _ _ _ Call Run Pub f) as [o [Stop H]].
  exists o. split;[exact Stop|]. destruct o as [t a| | |];try exact H.
  destruct H as [-> [-> [Keep Later]]].
  pose proof (proj2 (returned_guards _ _ _ _ (resupply _ f Call) Stop Pub)) as Replay.
  exact (conj eq_refl (conj eq_refl (conj Keep (guards_to_truth _ _ Later Replay)))).
Qed.
