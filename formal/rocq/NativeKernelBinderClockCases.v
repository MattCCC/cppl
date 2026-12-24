(* A pop advances the generation but does not refund the clock tick
   of its push. An element's own storage needs a separate request. *)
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

Lemma issued_minimum : forall E P h n m,
  issued E P h n m -> 2 * n + binder_changes P <= 2 * m.
Proof.
  intros E P. induction P; intros h n m Run; cbn [issued binder_changes] in *; try lia.
  1,5: destruct Run as [i [j [Lo [Paid Body]]]]; pose proof (paid_later _ _ _ _ _ Paid);
    specialize (IHP _ _ _ Body); lia.
  all: destruct Run as [i [Left Right]]; specialize (IHP1 _ _ _ Left);
    specialize (IHP2 _ _ _ Right); lia.
Qed.

Theorem guards_have_time : forall c P, guard_timing c P ->
  exists N l ctx q lim m r,
    validation_call (machine c) N l ctx q lim (length (traversal P [])) m r /\
    passed r /\ 2 * S l + length (traversal P []) <= 2 * m /\
    issued (machine c) (native_of_prop P) 0 (S l) m.
Proof.
  intros c P (N & l & w & ctx & q & k & lim & m & r & gl & ga & last & a &
    Params & Inspected & Validate & Good & [_ [Requests _]] & _).
  exists N, w, ctx, q, lim, m, r. split; [exact Validate|]. split; [exact Good|].
  split; [rewrite change_count; exact (issued_minimum _ _ _ _ _ Requests)|exact Requests].
Qed.

Definition siblings := PAnd (PAll u1 PFalse) (PEx u1 PFalse).

Example reuse_needs_two_counters :
  issued plain_platform (native_of_prop siblings) 0 7 9 /\
  length (traversal siblings []) = 4 /\ binder_peak (native_of_prop siblings) = 1.
Proof.
  split; [|split; reflexivity]. exists 8. split.
  - exists 7, 8. repeat split; reflexivity.
  - exists 8, 9. repeat split; reflexivity.
Qed.

Example no_counter_reuse : forall E n,
  ~ issued E (native_of_prop siblings) 0 n (S n).
Proof.
  intros E n Run. apply issued_minimum in Run.
  change (2 * n + 4 <= 2 * S n) in Run. lia.
Qed.

Definition indexed_binder := enc_ty (TIndexed u1 1).

Example separate_copy_tick :
  paid_push plain_platform 0 indexed_binder 7 9 /\ ~ paid_push plain_platform 0 indexed_binder 7 8.
Proof.
  split; [repeat split; reflexivity|]. intros [_ [_ Copy]].
  change (8 = 9 /\ serve plain_platform 8 0 (copy_needs indexed_binder) = None) in Copy. destruct Copy. discriminate.
Qed.

Example retained_array_copy_failure :
  let E := scheduled (example_platform true) (fun n => (n, Some 1)) in
  serve E 7 0 [Append binders 1] = None /\
  serve E 8 0 (copy_needs indexed_binder) = Some AllocationFailure /\
  forall m, ~ paid_push E 0 indexed_binder 7 m.
Proof.
  intros E. split; [reflexivity|]. split; [reflexivity|].
  intros m [_ [_ Copy]]. change (m = 9 /\ Some AllocationFailure = None) in Copy.
  destruct Copy. discriminate.
Qed.
