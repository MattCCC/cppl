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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.


(* Both derivations use the very same returned state, irrespective of
   the depth and model fields carried as metadata by the call record. *)
Definition acceptance_inputs c v :=
  exists P k, v = enc_of_prop P /\ goal c = native_of_prop P /\ supported_call c P /\
    evid_of_native (evidence c) = Some k /\ valid (signature_of (definitions c)) [] P = true /\
    checks (definitions c) (limits c) [] [] P k.

Theorem returned_guards : forall c after r v,
  supplied c -> ends (public_entry c) (before c) (Returned after r) ->
  verdict_of r = Publishes v ->
  public_execution c /\ acceptance_inputs c v.
Proof.
  intros c after r v (B & A & G & K & D & R1 & R2 & R3 & R4) [d Run] Verdict.
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  unfold public_entry in Run. unfold public_execution, acceptance_inputs, supported_call.
  destruct c as [E low depth [M n] ds rev C P e L a b u h].
  cbn [machine before definitions revision goal evidence limits context_argument goal_argument
    evidence_argument limits_argument memory next] in *.
  split.
  - destruct (check_trace type_of_ok describe_kind_holds check_under_holds E a b u h ds rev P e L M n
      B R1 R2 R3 R4 A G K D) as [o [[N More] Post]].
    pose proof (Run (Nat.max d N) (Nat.le_max_l _ _)) as Eq.
    rewrite (More _ (Nat.le_max_r _ _)) in Eq. injection Eq as ->.
    destruct Post as [_ [_ [(val & -> & _ & Trace)|[z ->]]]]; [exact Trace|discriminate Verdict].
  - destruct (check_replayable type_of_ok describe_kind_holds check_under_holds E a b u h ds rev P e L M n
      B R1 R2 R3 R4 A G K D) as [o [[N More] Post]].
    pose proof (Run (Nat.max d N) (Nat.le_max_l _ _)) as Eq.
    rewrite (More _ (Nat.le_max_r _ _)) in Eq. injection Eq as ->.
    destruct Post as [_ [_ [(val & Q & k & -> & Accepted & -> & Decode & Good & Checked & Bound)|[z ->]]]];
      [|discriminate Verdict].
    rewrite (verdict_accepted _ _ _ _ _ Accepted) in Verdict. injection Verdict as <-.
    exists Q,k. split;[reflexivity|]. split;[reflexivity|]. split.
    + exact (conj R1 (conj R4 (conj Bound (conj (proj1 (prop_fits_iff Q) R2) R3)))).
    + exact (conj Decode (conj Good Checked)).
Qed.

Lemma resupply : forall c f, supplied c -> supplied (scheduled_call c f).
Proof.
  intros c f (B & A & G & P & L & R1 & R2 & R3 & R4).
  split; [exact B|]. split; [exact A|]. split; [exact G|].
  split; [exact P|]. split; [exact L|].
  split; [exact (scheduled_objects c f _ R1)|]. split; [exact (scheduled_objects c f _ R2)|].
  split; [exact (scheduled_objects c f _ R3) | exact (scheduled_objects c f _ R4)].
Qed.

Theorem resupplied_execution : forall c after r v,
  supplied c -> ends (public_entry c) (before c) (Returned after r) ->
  verdict_of r = Publishes v -> forall f, replay_execution c after r f.
Proof.
  intros * Call Run Pub f. pose proof (resupply _ f Call) as S.
  destruct (captured_supplied _ S) as [o [Stop H]].
  exists o. split;[exact Stop|]. destruct o as [t a|t x| |];try contradiction.
  - destruct (allocator_returns (machine c) (scheduled (machine c) f)
      _ _ _ _ _ _ _ (fun _ => eq_refl) Run Stop) as [Eq Value].
    subst t a. split;[reflexivity|]. split;[reflexivity|].
    exact (conj (proj1 H) (proj1 (returned_guards _ _ _ _ S Stop Pub))).
  - destruct H as [Mem [_ Alloc]]. split;[exact Mem|]. split;[exact Alloc|].
    destruct Stop as [d Stop]. exact (failure_caused _ _ _ _ _ _ _ (Stop d (le_n d)) Alloc).
Qed.
