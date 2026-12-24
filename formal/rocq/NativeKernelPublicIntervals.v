(* One allocation policy for both projections at their original
   interval boundaries, the public entry and each guard. *)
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
  NativeKernelDepth KernelEntry NativeObligations NativeKernelSoundness NativeKernelGuardEntry NativeKernelAcceptance
  NativeKernelFrameBufferPublication NativeKernelFrameBufferPasses NativeKernelFrameBufferReuse NativeKernelFrameBufferSecond
  NativeKernelFrameBufferJoined NativeKernelAllocationAgreement NativeKernelFrameBufferChoice NativeKernelFrameBufferPolicy
  NativeKernelLogic NativeKernelValidation NativeKernelValidationSpace NativeKernelValidationPeak
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace NativeKernelPublicFrames NativeCxxAllocationAgreement NativeKernelPublicReuse NativeKernelPublicCapacity
  NativeKernelBinderTraversal NativeKernelBinderWindows NativeKernelBinderHistory NativeKernelBinderBuffers NativeKernelBinderPublication
  NativeKernelValidationClock NativeKernelValidationTicks NativeKernelBinderTimed NativeKernelPublicTicks NativeKernelAllocationReplay
  NativeKernelBinderIntervals NativeKernelBinderSlots NativeKernelBinderRequest NativeKernelBinderOutcome
  NativeKernelBinderAlignment NativeKernelBinderReuse NativeKernelBinderPasses NativeKernelPublicValidator NativeKernelPublicAlignment
  NativeKernelEvidenceClock NativeKernelEvidenceTicks NativeKernelEvidenceIntervals NativeKernelEvidenceRequests NativeKernelEvidenceSlots NativeKernelEvidenceSchedule NativeKernelEvidencePasses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition timed_call c after r ts Q :=
  let E := machine c in
  let P := quantified ts Q in
  let g := length (traversal P []) in
  exists N l w ctx q k lim m result t a,
    parameters (memory (before c)) (next (before c))
      (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c)
      (definitions c) (revision c) (goal c) (evidence c) (limits c) N l ctx q k lim /\
    inspected E N (S l) w ctx q k lim /\
    validation_call E N w ctx q lim g m result /\ passed result /\
    validation_projection E P N w q g m /\
    let h := S m in
    let V := evidence_frame N w (S g) h 0 in
    ends (kernel E (check_function "check_under" 0) (under_args ctx w h q k lim))
      (State V (S h)) (Returned t a) /\ passed a /\
    S h + 2 * length ts <= next t /\ introduction_ticks E ts 0 (S h) (next t) /\
    counter_replay E N w q g m (next t) ts Q
      (fun f => replay_entry c after r f /\
        rescheduled_validation E N w ctx q lim P g m result f /\
        rescheduled_under E ctx w h q k lim V t a f).

Lemma time_handoff : forall (under_ok : forall E, check_under_at E) c after r ts Q e,
  goal c = native_of_prop (quantified ts Q) -> evidence c = introductions ts e ->
  supported_call c (quantified ts Q) -> handoff c ts Q e ->
  (forall f, replay_entry c after r f) -> timed_call c after r ts Q.
Proof.
  intros under_ok c after r ts Q e Goal Ev Supported
    (N & l & w & ctx & q & k & lim & g & m & result & gl & ga & last & a &
     Params & Inspected & Time & Later & Validate & Good & Live & Check & Pass & Again & _) Public.
  pose proof (project_inputs under_ok _ _ Goal Supported _ _ _ _ _ _ _ _ _ _ Params Inspected Validate Good) as Timing.
  pose proof (proj1 Timing) as Gen. subst g.
  exists N, l, w, ctx, q, k, lim, m, result, (State (evidence_frame N w gl (S m) ga) last), a.
  split; [exact Params|]. split; [exact Inspected|]. split; [exact Validate|]. split; [exact Good|]. split; [exact Timing|].
  split; [exact Check|]. split; [exact Pass|].
  destruct Params as (M0 & n0 & M1 & n1 & M2 & n2 & _ & _ & _ & _ & B & _ & A & G & _ & H).
  apply (below_later _ w) in B; [|exact (Nat.lt_le_incl _ _ (proj1 Inspected))].
  destruct Supported as [C [D [Limit [Fit Ready]]]]. rewrite Goal in G. rewrite Ev in Ready.
  pose proof (accepted_introductions under_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Live Fit Ready Check Pass) as Paid.
  split; [exact (ticks_bound _ _ _ _ _ Paid)|]. split; [exact Paid|].
  eapply assign_both_passes; [exact B|exact G|exact Fit|exact Ready|exact Timing|exact Live|exact Paid|].
  intros f. split; [exact (Public f)|]. split; [|exact (Again f)].
  exact (repeat_validator under_ok _ _ _ _ _ _ _ _ _ _ _ _ _ B C D Limit A G H Fit Validate Good f).
Qed.

Theorem published_intervals : forall c after r v,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  fits_storage (machine c) binders (binder_peak (goal c)) /\
  exists P ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts, Q, e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    timed_call c after r ts Q /\ sound_goal c P.
Proof.
  intros c after r v Call Run Verdict.
  destruct (published_capacity c after r v Call Run Verdict)
    as (Space & P & ts & Q & e & Value & Goal & Prefix & Eq & Ev & Entry & Sound).
  destruct (published_inputs check_under_holds c after r v Call Run Verdict)
    as (A & k & _ & Input & Supported & _).
  assert (A = P) by (apply native_prop_injective; congruence). subst A.
  split; [exact Space|]. exists P, ts, Q, e.
  split; [exact Value|]. split; [exact Goal|]. split; [exact Prefix|].
  split; [exact Eq|]. split; [exact Ev|]. split; [|exact Sound].
  rewrite Eq in Goal, Supported.
  exact (time_handoff check_under_holds _ _ _ _ _ _ Goal Ev Supported Entry
    (fun f => replay_public _ _ _ f Call Run)).
Qed.
