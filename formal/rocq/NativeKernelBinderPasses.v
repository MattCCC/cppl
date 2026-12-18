(* Replay the captured validation methods through the first exception
   or through clear and the evidence prefix. The policy also applies
   to complete reruns of check and check_under at their own entries. *)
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
  NativeKernelBinderAlignment NativeKernelBinderReuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Local Opaque wp.

Lemma assign_validator : forall c P N l q m,
  below l N -> fetch N q = Some (enc_of_prop P) ->
  prop_fits P -> issued (machine c) (native_of_prop P) 0 (S l) m ->
  let E := machine c in
  let ops := traversal P [] in
  wp (binder_pass E P)
    (fun s _ => aligned E l q ops (local_frame N l 0) 0 (S l) m [] 5 (next s) None)
    (fun s d => aligned E l q ops (local_frame N l 0) 0 (S l) m [] 5 (next s) (Some d))
    (State (fresh_source P) 5).
Proof.
  intros c P N l q m Bound Read Fit Paid E ops.
  pose proof (fetch_root _ _ _ _ Read Bound) as Root.
  destruct (spare_object 0 P) as [Obj Parent].
  assert (Ext : extends N (local_frame N l 0)).
  { unfold local_frame. eapply extends_cons; [apply extends_refl|exact Bound|lia]. }
  assert (Old : lookup l (local_frame N l 0) = Some (Cell 0 (locals_value []))).
  { cbn [local_frame lookup]. now rewrite Nat.eqb_refl. }
  pose proof (issued_intervals E P [] _ [] 0 (S l) m Fit eq_refl (le_n _) Paid) as Intervals.
  exact (align_intervals _ _ _ _ _ _ _ _ _ Intervals l q (fresh_source P) 5 _ 6 _ 0
    (spare_below 0 P) (fresh_stacks E (definitions c) (revision c) (limits c) P (evidence c))
    Obj Parent eq_refl ltac:(lia) (fetch_extends _ _ _ _ Read Ext) Old).
Qed.

Definition replay_passes E N l q g m ts Q (Again : schedule -> Prop) :=
  let P := quantified ts Q in
  let cap := binder_peak (native_of_prop P) in
  let ops := traversal P [] in
  let h := S m in
  let V := evidence_frame N l (S g) h 0 in
  wp (binder_pass E P)
    (fun s _ => exists xs, sparse E 5 (next s) (S l) m xs /\
      wp (clear_source E)
        (fun t _ => t = s /\
          wp (clear_checker E l)
            (fun v _ => v = State (local_frame N l (S g)) h)
            (fun _ _ => False) (State (local_frame N l g) h) /\
          stacks_at E t (State V (S h)) l h [] [] cap 0 /\
          continued E l h q V ts cap xs
            (fun f => assigned f xs /\
              timed (scheduled E f) l q ops (State (local_frame N l 0) (S l))
                (State (local_frame N l g) m) /\ Again f) t)
        (fun _ _ => False) s)
    (fun s d => exists xs, sparse E 5 (next s) (S l) m xs /\
      let f := combined xs (S h) [] in
      assigned f xs /\
      interrupted (scheduled E f) l q ops (local_frame N l 0) (S l) m d /\ Again f)
    (State (fresh_source P) 5).

Lemma schedule_passes : forall c ts Q e N l ctx q k lim g m (Again : schedule -> Prop),
  let P := quantified ts Q in
  below l N -> fetch N q = Some (enc_of_prop P) ->
  prop_fits P -> fits_evid (introductions ts e) ->
  validation_projection (machine c) P N l q g m ->
  inputs_live (machine c) (definitions c) (limits c) ctx q k lim P (introductions ts e) N l (S g) (S m) ->
  (forall f, Again f) -> replay_passes (machine c) N l q g m ts Q Again.
Proof.
  intros c ts Q e N l ctx q k lim g m Again P B Read Fit Ready [Gen [Paid _]]
    [Start [[L H] [AK [Goal [ProofRead Live]]]]] Repeat.
  set (E := machine c) in *.
  set (cap := binder_peak (native_of_prop P)).
  assert (Size : length ts <= cap) by (unfold cap, P; rewrite prefix_peak; lia).
  assert (Space : fits_storage E binders cap).
  { exact (proj1 (proj1 Live 0 (Buffer l binders (types_of []) cap) eq_refl)). }
  eapply wp_mono; [eapply paired_wp;
    [exact (assign_validator c P N l q m B Read Fit Paid)
    |exact (binder_buffers E _ (revision c) _ P (evidence c) N l g m
      (RLoc ctx) (RLoc lim) Fit Start)]| |].
  - intros [M n] r [[xs [Plan Replay]] [_ [Bound [Obj [Parent Clear]]]]].
    exists xs. split; [exact Plan|].
    eapply wp_mono; [exact Clear| |auto].
    intros s _ [-> [Reset Both]]. split; [reflexivity|]. split; [exact Reset|]. split; [exact Both|].
    eapply continue_at; [exact Plan|cbn; lia| |exact Space|exact Size|
      exact (proj1 (inner_fits _ _ _ Fit Ready))|exact Bound|exact Both|exact Obj|exact L|exact H|exact Parent|exact Goal].
    intros f Slots. split; [exact Slots|]. split; [|exact (Repeat f)].
    specialize (Replay f Slots). cbn [result_at Nat.add local_frame update] in Replay.
    rewrite Nat.eqb_refl in Replay. now rewrite Gen.
  - intros s d [[xs [Plan Replay]] _]. exists xs. split; [exact Plan|].
    pose proof (arrange_assigns _ _ _ _ _ _ Plan (place_events (S (S m)) [] (fun i => (i, None)))) as Cover.
    exact (conj Cover (conj (Replay _ Cover) (Repeat _))).
Qed.
