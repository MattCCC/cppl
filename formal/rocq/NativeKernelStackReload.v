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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.


(* Fix the free space, header bases and initial memory once. A second
   traversal with the same contents reconstructs every header word. *)
Definition identical_projection E s t G H cl ca :=
  forall h g bs m,
    project_stacks E (memory t) G H cl ca h g bs m =
    project_stacks E (memory s) G H cl ca h g bs m.

Lemma projection_again : forall E s t G H cl ca,
  same_backing (memory s) (memory t) -> identical_projection E s t G H cl ca.
Proof.
  intros * [L R] h g bs m. unfold project_stacks, place_buffer. now rewrite L,R.
Qed.

Definition second_in_place E ds L ts Q e old f first s t :=
  let p := input_slot 4 in
  let G := scope_after ts [] in
  let policy := scheduled E f in
  let check := checker_layers E f 0 ts p in
  wp (source_layers E ts p)
    (fun last _ =>
      same_backing (memory s) (memory last) /\
      identical_projection E first last G [] (length ts) 0 /\
      wp check
        (fun u _ => second_window E f ts old t (length ts) s last u /\
          stack_checkpoint E last u 0 1 G [] (length ts) 0 /\
          wp (pops (pop_source E) (length ts))
            (fun v _ => identical_projection E s v [] [] (length ts) 0)
            (fun _ _ => False) last /\
          wp (next_check policy (input_ref 2) 0 1 (RLoc (innermost ts p)) (RLoc (innermost ts (input_slot 5)))
              (input_ref 3) (length ts))
            (fun v a => checked_under ds L [] [] (quantified ts Q) (introductions ts e) a /\
              return_with_storage E policy ds L [] [] (input_ref 2) (input_ref 3) 0 1 (memory t) (next t) ts (length ts) 0 last v)
            (fun v x => next u <= next v /\ disturbed (memory u) 0 1 v /\ substitution_fails x) u)
        (fun _ _ => False) t)
    (fun last x => same_backing (memory s) (memory last) /\
      exists before T rest,
      ts = before ++ T :: rest /\
      fetch (memory last) (innermost before p) = Some (enc_of_prop (PAll T (quantified rest Q))) /\
      wp check (fun _ _ => False)
        (fun u y => second_window E f ts old t (S (length before)) s last u /\
          same_allocation (Some x) (Some y) /\
          stack_checkpoint E last u 0 1 (scope_after before []) [] (length ts) 0 /\
          retained_buffers E s last [] (scope_after before []) [] (length ts) 0)
        t) s.

Theorem second_refill : forall E ds rev L ts Q e old f first s t,
  every ty_fits ts ->
  same_backing (memory first) (memory s) ->
  ready_goal E ds rev L (quantified ts Q) (introductions ts e) (capacity_after ts [] 0) s t ->
  second_with_storage E ds L ts Q e old f s t ->
  second_in_place E ds L ts Q e old f first s t.
Proof.
  intros E ds rev L ts Q e old f first [M n] [N m] Types Same Ready Run.
  destruct (cleared_arguments _ _ _ _ _ _ _ _ _ Ready) as [Obj [Source [Goal _]]].
  destruct Ready as [_ [_ [Bound [Live _]]]].
  rewrite (proj1 (prefix_capacity ts)) in Live.
  unfold second_in_place. unfold second_with_storage in Run.
  pose proof (fill_backing E 0 1 ts [] 0 Q Types [] (length ts) M n N m
    (input_slot 4) (input_slot 4) (le_n _) Bound Live Obj ltac:(discriminate) ltac:(discriminate)
    Source Goal) as Fill.
  eapply wp_mono;[exact (paired_posts _ _ _ _ _ _ _ Run Fill)| |].
  - intros last _ [Check Kept]. split;[exact Kept|]. split.
    + exact (projection_again _ _ _ _ _ _ _ (backing_chain _ _ _ Same Kept)).
    + eapply wp_mono;[exact Check| |].
      * intros u _ (Window & Both & Next). split;[exact Window|]. split;[exact Both|].
        split;[|exact Next]. eapply wp_mono;[exact (scope_pops E last u 0 1 ts [] [] _ _ (proj1 Both))| |].
        -- intros t val Pop. exact (projection_again E (State M n) t [] [] (length ts) 0 (backing_chain _ _ _ Kept Pop)).
        -- intros t x Bad. exact Bad.
      * intros u x Bad. exact Bad.
  - intros last x [(before & T & rest & Cut & Read & Check) Kept]. split;[exact Kept|].
    exists before,T,rest. split;[exact Cut|]. split;[exact Read|].
    eapply wp_mono;[exact Check| |].
    + intros u z Bad. exact Bad.
    + intros u y (Window & Alloc & Both). split;[exact Window|]. split;[exact Alloc|].
      assert (Size : capacity_after before [] (length ts) = length ts).
      { unfold capacity_after,scope_after. rewrite app_nil_r,length_rev. apply Nat.max_l.
        rewrite Cut,length_app. lia. }
      rewrite Size in Both. split;[exact Both|].
      exact (preserve_placement E (State M n) (State N m) last u 0 1 _ _ [] _ _ Live (proj1 Both) Kept).
Qed.
