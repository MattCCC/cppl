(* Validation chooses counters 7 and 12, with a copy at 8. The next
   stage starts at 16. The untouched request at 9 must still fail. *)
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
  NativeKernelBinderAlignment NativeKernelBinderReuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition two_scopes : entries :=
  [(7, [(5, Some 0); (6, None)]); (12, [(7, Some 1)])].

Example two_disjoint : forall E, sparse E 5 7 6 14 two_scopes.
Proof.
  intros E. eapply at_counter with (size := 0) (cap := 0) (m := 7).
  - lia.
  - exists 5, 6, [(6, None)]. split; [reflexivity|]. unfold external_order.
    cbn [chronological]. repeat split; lia.
  - eapply at_counter with (size := 0) (cap := 1) (m := 7).
    + cbn [length]. lia.
    + exists 7, 7, []. split; [reflexivity|]. unfold external_order.
      cbn [chronological]. repeat split; lia.
    + constructor. cbn [length]. lia.
Qed.

Example untouched_failure :
  let E := scheduled (example_platform true) (combined two_scopes 16 [(8, Some 1)]) in
  serve E 9 0 [Append binders 1] = Some AllocationFailure /\
  serve E 12 0 [Append binders 1] = None /\
  serve E 16 0 [Append binders 1] = None /\
  serve E 17 0 [Append binders 1] = Some AllocationFailure.
Proof. repeat split; reflexivity. Qed.

Example no_overlap : forall E n m a b i j es fs rest,
  j < i + length es ->
  ~ sparse E n m a b ((i, es) :: (j, fs) :: rest).
Proof.
  intros E n m a b i j es fs rest Early Plan.
  inversion Plan; subst.
  match goal with Tail : sparse _ _ _ _ _ ((_, _) :: _) |- _ =>
    inversion Tail; subst; unfold event in *; lia end.
Qed.

Example no_overrun : forall E n m a b i es rest,
  b < i + length es -> ~ sparse E n m a b ((i, es) :: rest).
Proof.
  intros E n m a b i es rest Early Plan.
  inversion Plan; subst.
  match goal with Tail : sparse _ _ _ _ _ _ |- _ =>
    apply sparse_end in Tail; unfold event in *; lia end.
Qed.

Example cannot_replace_copy : forall f v,
  assigned f two_scopes -> f 8 <> (v, Some 1).
Proof.
  intros f v [[_ [Copy _]] _]. change (f 8 = (6, None)) in Copy. congruence.
Qed.
