(* Carry the validator's array through the actual frame handoff.
   The second replay uses the entry and exit clocks of check_under.
   Neither projection compresses away other calls' allocator slots. *)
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
  NativeKernelBinderAlignment NativeKernelBinderReuse NativeKernelBinderPasses NativeKernelPublicValidator NativeKernelPublicAlignment
  NativeKernelEvidenceClock NativeKernelEvidenceTicks NativeKernelEvidenceIntervals NativeKernelEvidenceRequests NativeKernelEvidenceSlots NativeKernelEvidenceSchedule.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition validation_result E N l q g m P xs (Again : schedule -> Prop) f :=
  assigned f xs /\
  timed (scheduled E f) l q (traversal P []) (State (local_frame N l 0) (S l))
    (State (local_frame N l g) m) /\ Again f.

Definition counter_replay E N l q g m last ts Q (Again : schedule -> Prop) :=
  let P := quantified ts Q in
  let cap := binder_peak (native_of_prop P) in
  let h := S m in
  let V := evidence_frame N l (S g) h 0 in
  let p := input_slot 4 in
  wp (binder_pass E P)
    (fun s _ => exists xs, sparse E 5 (next s) (S l) m xs /\
      wp (clear_source E)
        (fun t _ => t = s /\
          wp (clear_checker E l)
            (fun v _ => v = State (local_frame N l (S g)) h)
            (fun _ _ => False) (State (local_frame N l g) h) /\
          stacks_at E t (State V (S h)) l h [] [] cap 0 /\
          let answer := under_policy E l h q V (S g) ts Q cap xs last (next t)
            (validation_result E N l q g m P xs Again) in
          wp (source_layers E ts p) (fun u _ => answer u None) (fun u d => answer u (Some d)) t)
        (fun _ _ => False) s)
    (fun s d => exists xs, sparse E 5 (next s) (S l) m xs /\
      let f := original_slots xs in
      assigned f xs /\ preserves_gaps E xs f /\
      interrupted (scheduled E f) l q (traversal P []) (local_frame N l 0) (S l) m d /\ Again f)
    (State (fresh_source P) 5).

Local Opaque wp.

Lemma assign_both_passes : forall c ts Q e N l ctx q k lim g m last (Again : schedule -> Prop),
  let P := quantified ts Q in
  below l N -> fetch N q = Some (enc_of_prop P) ->
  prop_fits P -> fits_evid (introductions ts e) ->
  validation_projection (machine c) P N l q g m ->
  inputs_live (machine c) (definitions c) (limits c) ctx q k lim P (introductions ts e) N l (S g) (S m) ->
  introduction_ticks (machine c) ts 0 (S (S m)) last ->
  (forall f, Again f) -> counter_replay (machine c) N l q g m last ts Q Again.
Proof.
  intros c ts Q e N l ctx q k lim g m last Again P B Read Fit Ready [Gen [Paid _]]
    [Start [[L H] [AK [Goal [ProofRead Live]]]]] Evidence Repeat.
  set (E := machine c) in *.
  set (cap := binder_peak (native_of_prop P)).
  assert (Size : length ts <= cap) by (unfold cap, P; rewrite prefix_peak; lia).
  eapply wp_mono; [eapply paired_wp;
    [exact (assign_validator c P N l q m B Read Fit Paid)
    |exact (binder_buffers E _ (revision c) _ P (evidence c) N l g m
      (RLoc ctx) (RLoc lim) Fit Start)]| |].
  - intros [M n] r [[xs [Plan Replay]] [Match [Bound [Obj [Parent Clear]]]]].
    destruct (shadow_after _ _ _ _ _ Match eq_refl) as (W & j & Both & Arg).
    exists xs. split; [exact Plan|].
    eapply wp_mono; [exact Clear| |auto].
    intros s _ [-> [Reset Stacks]]. split; [reflexivity|]. split; [exact Reset|]. split; [exact Stacks|].
    pose proof (sparse_end _ _ _ _ _ _ Plan) as Clock.
    eapply second_alignment; [exact Plan| |exact (proj1 (inner_fits _ _ _ Fit Ready))|exact Size|
      exact Evidence|exact Bound|exact Obj|exact Parent|exact Both|exact Arg|exact Stacks|exact L|exact H|exact Goal| |].
    + intros f Slots. split; [exact Slots|]. split; [|exact (Repeat f)].
      specialize (Replay f Slots). cbn [result_at Nat.add local_frame update] in Replay.
      rewrite Nat.eqb_refl in Replay. now rewrite Gen.
    + unfold evidence_frame, local_frame. apply lookup_there; [|lia]. cbn [lookup]. now rewrite Nat.eqb_refl.
    + cbn [evidence_frame lookup]. now rewrite Nat.eqb_refl.
  - intros s d [[xs [Plan Replay]] _]. exists xs. split; [exact Plan|].
    pose proof (arrange_assigns _ _ _ _ _ _ Plan (fun i => (i, None))) as Cover.
    exact (conj Cover (conj (slots_preserve _ _) (conj (Replay _ Cover) (Repeat _)))).
Qed.
