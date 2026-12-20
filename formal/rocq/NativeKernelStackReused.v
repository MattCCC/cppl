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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition physical_reuse E ds L ctx l h q k lim V ts Q e :=
  let P := quantified ts Q in
  let cap := binder_peak (native_of_prop P) in
  let p := input_slot 4 in
  wp (source_layers E ts p)
    (fun s _ =>
      nested_with_storage E ds L [] [] (RLoc ctx) (RLoc lim) l h V (S h) ts cap 0 p q k Q e 0 5 s /\
      exists es, layer_events E 0 cap (length ts) 5 (next s) es /\
        reused E (prefix_schedule (S h) es) (S h) 0 cap (length ts) es /\
        wp (checker_layers E (prefix_schedule (S h) es) l ts q)
          (fun u _ => stack_checkpoint E s u l h (scope_after ts []) [] cap 0) (fun _ _ => False) (State V (S h)))
    (fun s x =>
      stopped_with_storage E l h ts [] [] cap 0 p q Q 5 V (S h) s x /\
      exists before T rest es, ts = before ++ T :: rest /\
        layer_events E 0 cap (S (length before)) 5 (next s) es /\
        reused E (prefix_schedule (S h) es) (S h) 0 cap (S (length before)) es /\
        wp (checker_layers E (prefix_schedule (S h) es) l ts q)
          (fun _ _ => False) (fun u y => same_allocation (Some x) (Some y) /\
            stack_checkpoint E s u l h (scope_after before []) [] cap 0)
          (State V (S h)))
    (State (spare_heap cap P) 5).


Theorem reused_storage : forall E ds L ctx l h q k lim V ts Q e,
  reused_prefix E ds L ctx l h q k lim V ts Q e -> physical_reuse E ds L ctx l h q k lim V ts Q e.
Proof.
  intros * Run. unfold reused_prefix in Run. unfold physical_reuse.
  eapply wp_mono;[exact Run| |].
  - intros s r [Nested (es & Events & Reused & Check)].
    split;[eapply nested_storage;exact Nested|].
    exists es. split;[exact Events|]. split;[exact Reused|].
    eapply wp_mono;[exact Check| |].
    + intros u z Both. exact (checkpoint_live _ _ _ _ _ _ _ _ _ Both).
    + intros u z Bad. exact Bad.
  - intros s x [Stop (before & T & rest & es & Eq & Time & Prior & Check)].
    split;[eapply stopped_checkpoint;exact Stop|].
    exists before,T,rest,es. split;[exact Eq|]. split;[exact Time|].
    split;[exact Prior|]. eapply wp_mono;[exact Check| |].
    + intros u y Bad. exact Bad.
    + intros u y [Same Both]. exact (conj Same (checkpoint_live _ _ _ _ _ _ _ _ _ Both)).
Qed.
