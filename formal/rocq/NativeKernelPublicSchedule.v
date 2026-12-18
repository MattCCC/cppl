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
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace NativeKernelPublicFrames NativeCxxAllocationAgreement NativeKernelPublicReuse NativeKernelPublicCapacity
  NativeKernelBinderTraversal NativeKernelBinderWindows NativeKernelBinderHistory NativeKernelBinderBuffers NativeKernelBinderPublication
  NativeKernelValidationClock NativeKernelValidationTicks NativeKernelBinderTimed NativeKernelPublicTicks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Theorem published_schedule : forall c after r v,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  fits_storage (machine c) binders (binder_peak (goal c)) /\
  exists P ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts, Q, e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    guard_timing c P /\ buffer_execution c ts Q e /\ sound_goal c P.
Proof.
  intros c after r v Call Run Verdict.
  destruct (published_buffers c after r v Call Run Verdict)
    as (Space & P & ts & Q & e & Value & Goal & Prefix & Eq & Ev & Buffers & Sound).
  destruct (published_inputs check_under_holds c after r v Call Run Verdict)
    as (A & k & _ & Input & Supported & _).
  assert (A = P) by (apply native_prop_injective; congruence). subst A.
  split; [exact Space|]. exists P, ts, Q, e.
  split; [exact Value|]. split; [exact Goal|]. split; [exact Prefix|].
  split; [exact Eq|]. split; [exact Ev|]. split; [|exact (conj Buffers Sound)].
  exact (projection_issued _ _ _ _ _ (project_inputs check_under_holds c P Goal Supported) Buffers).
Qed.
