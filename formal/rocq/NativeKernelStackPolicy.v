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
From CppL Require Import NativeKernelStackSecond.
From CppL Require Import NativeKernelStackValidation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition physical_policy E ds rev L ts Q e :=
  let P := quantified ts Q in
  let V := fresh_checker ds rev L P (introductions ts e) in
  wp (source_layers E ts (input_slot 4))
    (fun s _ =>
      exists old f, layer_events E 0 0 (length ts) 5 (next s) old /\ covers f 6 old /\
        wp (checker_layers E f 0 ts (input_slot 4))
          (fun u _ => next u = 6 + length old /\
            stack_checkpoint E s u 0 1 (scope_after ts []) [] (length ts) 0 /\
            wp (validate_inner (scheduled E f) ts)
              (fun t a => after_validation_storage E ds rev L ts Q e old s t a f)
              (fun t x => next u <= next t /\ disturbed (memory u) 0 1 t /\ only_allocation x) u)
          (fun _ _ => False) (State V 6))
    (stopped_with_storage E 0 1 ts [] [] 0 0 (input_slot 4) (input_slot 4) Q 5 V 6)
    (State (fresh_source P) 5).

Theorem one_policy_storage : forall E ds rev L ts Q e,
  one_policy E ds rev L ts Q e -> physical_policy E ds rev L ts Q e.
Proof.
  intros * Run. unfold one_policy in Run. unfold physical_policy.
  eapply wp_mono;[exact Run| |].
  - intros s r (old & f & Events & Covers & Checker).
    exists old,f. split;[exact Events|]. split;[exact Covers|].
    eapply wp_mono;[exact Checker| |].
    + intros u z (Time & Both & Validate). split;[exact Time|].
      split;[exact (checkpoint_live _ _ _ _ _ _ _ _ _ Both)|].
      eapply wp_mono;[exact Validate| |].
      * intros t a After. exact (validation_storage E ds rev L ts Q e old s u t a f Both After).
      * intros t x Fail. exact Fail.
    + intros u x Bad. exact Bad.
  - intros s d Stopped. exact (stopped_checkpoint _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Stopped).
Qed.

Theorem published_physical_policy : forall c after r v,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  exists P ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    physical_policy (machine c) (definitions c) (revision c) (limits c) ts Q e /\
    sound_goal c P.
Proof.
  intros * Call Run Pub.
  destruct (published_policy _ _ _ _ Call Run Pub)
    as (P & ts & Q & e & Value & Goal & Peeling & All & Intro & Replay & Sound).
  exists P,ts,Q,e.
  exact (conj Value (conj Goal (conj Peeling (conj All (conj Intro
    (conj (one_policy_storage _ _ _ _ _ _ _ Replay) Sound)))))).
Qed.
