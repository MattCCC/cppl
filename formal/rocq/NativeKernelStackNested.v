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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition nested_with_storage E ds L G H pc pd pl pa V m ts cl ca p q b Q e depth n s :=
  below (next s) (memory s) /\
  fetch (memory s) (innermost ts p) = Some (enc_of_prop Q) /\
  exists es, layer_events E (length G) cl (length ts) n (next s) es /\
    let f := prefix_schedule m es in
    let policy := scheduled E f in
    wp (checker_layers E f pl ts q)
      (fun u _ => next u = m + length es /\
        stack_checkpoint E s u pl pa (scope_after ts G) H (capacity_after ts G cl) ca /\
        wp (next_check policy pc pl pa (RLoc (innermost ts q)) (RLoc (innermost ts b))
            pd (depth + length ts))
          (fun t a => checked_under ds L G H (quantified ts Q) (introductions ts e) a /\
            return_with_storage E policy ds L G H pc pd pl pa V m ts cl ca s t)
          (fun t x => next u <= next t /\ disturbed (memory u) pl pa t /\ substitution_fails x) u)
      (fun _ _ => False) (State V m).

Theorem nested_storage : forall E ds L G H pc pd pl pa V m ts cl ca p q b Q e depth n s,
  nested_run E ds L G H pc pd pl pa V m ts cl ca p q b Q e depth n s ->
  nested_with_storage E ds L G H pc pd pl pa V m ts cl ca p q b Q e depth n s.
Proof.
  intros * (Bound & Read & events & History & Run).
  split;[exact Bound|]. split;[exact Read|]. exists events. split;[exact History|].
  eapply wp_mono;[exact Run| |].
  - intros u r (Time & Both & Check). split;[exact Time|].
    split;[exact (checkpoint_live _ _ _ _ _ _ _ _ _ Both)|].
    eapply wp_mono;[exact Check| |].
    + intros t a [Checked Resume]. split;[exact Checked|].
      eapply return_keeps_storage with (u:=u);[exact Both|exact Resume].
    + intros t x Fail. exact Fail.
  - intros u ex Bad. exact Bad.
Qed.
