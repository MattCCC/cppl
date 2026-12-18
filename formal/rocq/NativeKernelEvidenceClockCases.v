(* These examples test the interval constraints. A full execution
   pays for other calls in addition to the parameter and push. *)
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
  NativeKernelValidationClock NativeKernelValidationTicks NativeKernelBinderTimed NativeKernelPublicTicks NativeKernelAllocationReplay
  NativeKernelBinderIntervals NativeKernelBinderSlots NativeKernelBinderRequest NativeKernelBinderOutcome
  NativeKernelBinderAlignment NativeKernelBinderReuse NativeKernelBinderPasses NativeKernelPublicValidator NativeKernelPublicAlignment
  NativeKernelEvidenceClock NativeKernelEvidenceTicks NativeKernelEvidenceIntervals NativeKernelEvidenceRequests NativeKernelEvidenceSlots NativeKernelEvidenceSchedule NativeKernelEvidencePasses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Example entry_tick_is_taken : forall E T n,
  ~ introduction_ticks E [T] 0 n (S n).
Proof.
  intros E T n Run. apply ticks_bound in Run. cbn [length] in Run. lia.
Qed.

Example consecutive_pushes_too_short : forall E T U n,
  ~ introduction_ticks E [T; U] 0 n (n + 3).
Proof.
  intros E T U n Run. apply ticks_bound in Run. cbn [length] in Run. lia.
Qed.

Example separate_copy_and_parameter :
  introduction_ticks plain_platform [u1; TIndexed u1 1] 0 10 15.
Proof.
  exists 11, 12. split; [lia|]. split; [repeat split; reflexivity|].
  exists 13, 15. split; [lia|]. split; [repeat split; reflexivity|]. constructor.
Qed.

Example no_slot_for_indexed_copy : forall E n,
  ~ introduction_ticks E [TIndexed u1 1] 0 n (n + 2).
Proof.
  intros E n [i [j [Lo [[_ [_ Copy]] Time]]]].
  change (j = S (S i) /\ serve E (S i) 0 (copy_needs (enc_ty (TIndexed u1 1))) = None) in Copy.
  cbn [introduction_ticks] in Time. lia.
Qed.

Example preserve_gap_before_evidence_push :
  let slots : entries := [(7, [(5, Some 0)]); (13, [(8, Some 1)])] in
  let E := scheduled (example_platform true) (original_slots slots) in
  serve E 11 0 [Append binders 1] = Some AllocationFailure /\
  serve E 12 0 [Append binders 1] = Some AllocationFailure /\
  serve E 13 0 [Append binders 1] = None.
Proof. repeat split; reflexivity. Qed.

Example empty_prefix_uses_no_push : forall E q N n,
  wp (source_layers E [] q)
    (fun s _ => s = State N n) (fun _ _ => False) (State N n).
Proof. intros. apply wp_ret. reflexivity. Qed.
