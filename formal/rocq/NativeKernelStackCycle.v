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
From CppL Require Import NativeKernelStackSecond NativeKernelStackValidation NativeKernelStackFill.
From CppL Require Import NativeKernelStackReload NativeKernelStackPolicy.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition after_validation_in_place E ds rev L ts Q e old s t a f :=
  let policy := scheduled E f in
  wp (pops (pop_source E) (length ts))
    (fun s' _ => next s' = next s /\ same_backing (memory s) (memory s') /\
      wp (pops (pop_checker policy 0) (length ts))
        (fun t' _ => next t' = next t /\
          (refused a \/ (passed a /\
            wp (clear_source E)
              (fun v _ => v = s' /\ wp (clear_checker policy 0)
                (fun u _ => next u = next t' /\
                  ready_goal E ds rev L (quantified ts Q) (introductions ts e) (capacity_after ts [] 0) v u /\
                  retained_buffers E s v (scope_after ts []) [] [] (length ts) 0 /\
                  second_in_place E ds L ts Q e old f s v u)
                (fun _ _ => False) t')
              (fun _ _ => False) s')))
        (fun _ _ => False) t)
    (fun _ _ => False) s.

Theorem validation_in_place : forall E ds rev L ts Q e old s t a f,
  every ty_fits ts ->
  after_validation_storage E ds rev L ts Q e old s t a f ->
  after_validation_in_place E ds rev L ts Q e old s t a f.
Proof.
  intros * Types Run. unfold after_validation_storage in Run. unfold after_validation_in_place.
  eapply wp_mono;[exact Run| |].
  - intros s' v (Eq & Kept & Resume). split;[exact Eq|]. split;[exact Kept|].
    eapply wp_mono;[exact Resume| |].
    + intros t' w [Time Result]. split;[exact Time|].
      destruct Result as [Refused|[Passed Clear]];[now left|right]. split;[exact Passed|].
      eapply wp_mono;[exact Clear| |].
      * intros src r [Equal Reset]. subst src. split;[reflexivity|].
        eapply wp_mono;[exact Reset| |].
        -- intros chk z (Count & Ready & Retained & Second). split;[exact Count|]. split;[exact Ready|].
           exact (conj Retained (second_refill E ds rev L ts Q e old f s s' chk Types Kept Ready Second)).
        -- intros chk x Bad. exact Bad.
      * intros src x Bad. exact Bad.
    + intros t' x Bad. exact Bad.
  - intros s' x Bad. exact Bad.
Qed.

Definition in_place_policy E ds rev L ts Q e :=
  let P := quantified ts Q in
  let V := fresh_checker ds rev L P (introductions ts e) in
  wp (source_layers E ts (input_slot 4))
    (fun s _ =>
      exists old f, layer_events E 0 0 (length ts) 5 (next s) old /\ covers f 6 old /\
        wp (checker_layers E f 0 ts (input_slot 4))
          (fun u _ => next u = 6 + length old /\
            stack_checkpoint E s u 0 1 (scope_after ts []) [] (length ts) 0 /\
            wp (validate_inner (scheduled E f) ts)
              (fun t a => after_validation_in_place E ds rev L ts Q e old s t a f)
              (fun t x => next u <= next t /\ disturbed (memory u) 0 1 t /\ only_allocation x) u)
          (fun _ _ => False) (State V 6))
    (stopped_with_storage E 0 1 ts [] [] 0 0 (input_slot 4) (input_slot 4) Q 5 V 6)
    (State (fresh_source P) 5).

Theorem in_place_passes : forall E ds rev L ts Q e,
  every ty_fits ts ->
  physical_policy E ds rev L ts Q e ->
  in_place_policy E ds rev L ts Q e.
Proof.
  intros * Types Run. unfold physical_policy in Run. unfold in_place_policy.
  eapply wp_mono;[exact Run| |].
  - intros s r (old & f & Events & Covers & Checker).
    exists old,f. split;[exact Events|]. split;[exact Covers|].
    eapply wp_mono;[exact Checker| |].
    + intros u z (Time & Both & Validate). split;[exact Time|]. split;[exact Both|].
      eapply wp_mono;[exact Validate| |].
      * intros t a After. exact (validation_in_place E ds rev L ts Q e old s t a f Types After).
      * intros t x Fail. exact Fail.
    + intros u x Bad. exact Bad.
  - intros s d Stopped. exact Stopped.
Qed.
