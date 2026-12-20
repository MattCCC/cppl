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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition after_validation_storage E ds rev L ts Q e old s t a f :=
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
                  second_with_storage E ds L ts Q e old f v u)
                (fun _ _ => False) t')
              (fun _ _ => False) s')))
        (fun _ _ => False) t)
    (fun _ _ => False) s.

Theorem validation_storage : forall E ds rev L ts Q e old s u t a f,
  stacks_at E s u 0 1 (scope_after ts []) [] (length ts) 0 ->
  NativeKernelFrameBufferChoice.after_validation E ds rev L ts Q e old s t a f ->
  after_validation_storage E ds rev L ts Q e old s t a f.
Proof.
  intros * Before Return.
  pose proof (scope_pops E s u 0 1 ts [] [] _ _ Before) as Pop.
  unfold NativeKernelFrameBufferChoice.after_validation in Return.
  unfold after_validation_storage.
  eapply wp_mono;[exact (normal_postconditions _ _ _ _ _ Return Pop)| |].
  - intros s' v [[Eq Resume] Same]. split;[exact Eq|]. split;[exact Same|].
    eapply wp_mono;[exact Resume| |].
    + intros t' w [Time Result]. split;[exact Time|].
      destruct Result as [Refused|[Passed Clear]];[now left|right]. split;[exact Passed|].
      eapply wp_mono;[exact Clear| |].
      * intros src r [Equal Reset]. subst src. split;[reflexivity|].
        eapply wp_mono;[exact Reset| |].
        -- intros chk z (Count & Ready & Second). split;[exact Count|]. split;[exact Ready|].
           destruct Ready as [_ [_ [_ [After _]]]].
           rewrite (proj1 (prefix_capacity ts)) in After.
           exact (conj (preserve_placement E s u s' chk 0 1 _ _ [] _ _ Before After Same)
             (second_storage _ _ _ _ _ _ _ _ _ _ Second)).
        -- intros chk x Bad. exact Bad.
      * intros src x Bad. exact Bad.
    + intros t' x Bad. exact Bad.
  - intros s' x Bad. exact Bad.
Qed.
