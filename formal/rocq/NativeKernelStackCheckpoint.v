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

Definition stack_checkpoint E s u pl pa G H cl ca :=
  stacks_at E s u pl pa G H cl ca /\
  stack_projection E (memory s) G H cl ca /\
  stack_capacity_result E (memory s) G H cl ca.

Theorem checkpoint_live : forall E s u pl pa G H cl ca,
  stacks_at E s u pl pa G H cl ca ->
  stack_checkpoint E s u pl pa G H cl ca.
Proof.
  intros * Run. exact (conj Run (conj (checked_projection _ _ _ _ _ _ _ _ _ Run)
    (capacity_result _ _ _ _ _ _ _ _ _ Run))).
Qed.

(* On a thrown push, the failed request has a recorded tick but did
   not extend the live prefix. The replay starts from the same heap. *)
Definition stopped_with_storage E pl pa ts G H cl ca p q Q n V m s d :=
  below (next s) (memory s) /\
  exists before T rest es W, ts = before ++ T :: rest /\
    layer_events E (length G) cl (S (length before)) n (next s) es /\
    apart_cells pl pa V W /\
    fetch (memory s) (innermost before p) = Some (enc_of_prop (PAll T (quantified rest Q))) /\
    fetch W (innermost before q) = Some (enc_of_prop (PAll T (quantified rest Q))) /\
    stack_checkpoint E s (State W (m + length es)) pl pa
      (scope_after before G) H (capacity_after before G cl) ca /\
    forall f, covers f m es -> wp (checker_layers E f pl ts q) (fun _ _ => False)
      (fun u e => u = State W (m + length es) /\ same_allocation (Some d) (Some e)) (State V m).

Theorem stopped_checkpoint : forall E pl pa ts G H cl ca p q Q n V m s d,
  stopped_at E pl pa ts G H cl ca p q Q n V m s d ->
  stopped_with_storage E pl pa ts G H cl ca p q Q n V m s d.
Proof.
  intros * [Bound (before & T & rest & events & W & Eq & Time & Apart & Left & Right & Both & Replay)].
  split;[exact Bound|]. exists before,T,rest,events,W.
  exact (conj Eq (conj Time (conj Apart (conj Left (conj Right
    (conj (checkpoint_live _ _ _ _ _ _ _ _ _ Both) Replay)))))).
Qed.
