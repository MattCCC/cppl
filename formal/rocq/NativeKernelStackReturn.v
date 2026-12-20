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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition return_with_storage E policy ds L G H pc pd pl pa V m ts cl ca s t :=
  wp (pops (pop_source E) (length ts))
    (fun s' _ => next s' = next s /\ objects_intact (memory s) (memory s') /\
      same_backing (memory s) (memory s') /\
      wp (pops (pop_checker policy pl) (length ts))
        (fun t' _ => next t' = next t /\
          restored E ds L G H pc pd pl pa V m (capacity_after ts G cl) ca s' t' /\
          retained_buffers E s s' (scope_after ts G) G H (capacity_after ts G cl) ca)
        (fun _ _ => False) t)
    (fun _ _ => False) s.

Theorem scope_pops : forall E s u pl pa ts G H cl ca,
  stacks_at E s u pl pa (scope_after ts G) H cl ca ->
  wp (pops (pop_source E) (length ts))
    (fun v _ => same_backing (memory s) (memory v)) (fun _ _ => False) s.
Proof.
  intros * Both. pose proof (popped_backing E s u pl pa G H cl ca (rev ts) Both) as Pop.
  now rewrite length_rev in Pop.
Qed.

Theorem return_keeps_storage : forall E policy ds L G H pc pd pl pa V m ts cl ca s u t,
  stacks_at E s u pl pa (scope_after ts G) H (capacity_after ts G cl) ca ->
  resume_calls E policy ds L G H pc pd pl pa V m ts cl ca s t ->
  return_with_storage E policy ds L G H pc pd pl pa V m ts cl ca s t.
Proof.
  intros * Before Return.
  pose proof (scope_pops E s u pl pa ts G H _ _ Before) as Pop.
  unfold resume_calls in Return. unfold return_with_storage.
  eapply wp_mono;[exact (normal_postconditions _ _ _ _ _ Return Pop)| |].
  - intros s' v [(Eq & Intact & Resume) Same].
    split;[exact Eq|]. split;[exact Intact|]. split;[exact Same|].
    eapply wp_mono;[exact Resume| |].
    + intros t' w [Time R].
      exact (conj Time (conj R (preserve_placement E s u s' t' pl pa _ _ H _ _
        Before (proj1 (proj2 R)) Same))).
    + intros t' ex X. exact X.
  - intros s' ex X. exact X.
Qed.
