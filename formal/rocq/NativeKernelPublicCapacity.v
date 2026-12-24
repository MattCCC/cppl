(* A publication supplies the identities of the two stack objects,
   their generations at handoff, the live parameters and the byte
   bound. Only the source heap for the array replay is constructed. *)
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
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace NativeKernelPublicFrames NativeCxxAllocationAgreement
  NativeKernelPublicReuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition handoff c ts Q e :=
  let E := machine c in
  let P := quantified ts Q in
  exists N l w ctx q k lim g m r gl ga last a,
    parameters (memory (before c)) (next (before c))
      (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c)
      (definitions c) (revision c) (goal c) (evidence c) (limits c) N l ctx q k lim /\
    inspected E N (S l) w ctx q k lim /\
    S w <= m /\ S (S m) <= last /\
    ends (kernel E (check_function "validate_proposition" 0)
      [RLoc ctx; RLoc (at_cell w); RLoc q; RLoc lim; RVal (VInt (KI 32) 0)])
      (State (local_frame N w 0) (S w)) (Returned (State (local_frame N w g) m) r) /\
    passed r /\
    let h := S m in
    let V := evidence_frame N w (S g) h 0 in
    let t := State (evidence_frame N w gl h ga) last in
    inputs_live E (definitions c) (limits c) ctx q k lim P (introductions ts e) N w (S g) h /\
    ends (kernel E (check_function "check_under" 0) (under_args ctx w h q k lim)) (State V (S h)) (Returned t a) /\
    passed a /\
    (forall f, rescheduled_under E ctx w h q k lim V t a f) /\
    reused_prefix E (definitions c) (limits c) ctx w h q k lim V ts Q e.

Lemma entry_handoff : forall (under_ok : forall E, check_under_at E) c ts Q e,
  public_execution c -> goal c = native_of_prop (quantified ts Q) ->
  evidence c = introductions ts e -> supported_call c (quantified ts Q) ->
  length ts <= S (max_term_depth (limits c)) ->
  fits_storage (machine c) binders (binder_peak (goal c)) /\ handoff c ts Q e.
Proof.
  intros under_ok c ts Q e Trace Goal ProofTerm Supported Depth.
  pose proof (public_peak under_ok c _ Trace Goal Supported) as Space.
  split; [exact Space|]. rewrite Goal in Space.
  destruct Supported as [C [D [Limit [Fit Ready]]]].
  destruct Trace as (N & l & w & ctx & q & k & lim & Inputs & Inspected &
    g & m & gl & ga & last & r & a & Time & Later & Run & Passed & Check & Good & _).
  exists N, l, w, ctx, q, k, lim, g, m, r, gl, ga, last, a.
  split; [exact Inputs|]. split; [exact Inspected|]. split; [exact Time|]. split; [exact Later|]. split; [exact Run|]. split; [exact Passed|].
  destruct Inputs as (M0 & n0 & M1 & n1 & M2 & n2 & _ & _ & _ & _ & B & _ & A & G & K & H).
  rewrite Goal in G. rewrite ProofTerm in K, Ready.
  pose proof (live_arguments (machine c) _ _ _ _ _ _ _ (quantified ts Q) (introductions ts e)
    N w (S g) (S m) (below_later _ _ _ B (Nat.lt_le_incl _ _ (proj1 Inspected))) ltac:(lia) C D Limit A G K H Space) as Live.
  split; [exact Live|]. split; [exact Check|]. split; [exact Good|]. split.
  - exact (repeat_under under_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live Fit Ready Check Good).
  - exact (reuse_from_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live Fit Ready Depth).
Qed.

Theorem published_capacity : forall c after r v,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  fits_storage (machine c) binders (binder_peak (goal c)) /\
  exists P ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts, Q, e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    handoff c ts Q e /\ sound_goal c P.
Proof.
  intros c after r v Call Run Verdict.
  destruct (published_execution c after r v Call Run Verdict) as [Trace _].
  destruct (published_inputs check_under_holds c after r v Call Run Verdict)
    as (P & k & Value & Goal & Supported & Decode & Good & Checked).
  destruct (peel P (evidence c) (S (max_term_depth (limits c)))) as [[ts Q] e] eqn:Prefix.
  destruct (peel_exact _ _ _ _ _ _ Prefix) as [Eq [Ev [_ Depth]]].
  pose proof (checked_sound _ _ _ Call Goal Good Decode Checked) as Sound.
  rewrite Eq in Goal, Supported.
  destruct (entry_handoff check_under_holds c ts Q e Trace Goal Ev Supported Depth) as [Bound Use].
  split; [exact Bound|]. exists P, ts, Q, e.
  split; [exact Value|]. split; [now rewrite Eq|]. split; [exact Prefix|].
  exact (conj Eq (conj Ev (conj Use Sound))).
Qed.

Corollary oversized_validation_refused : forall c after r,
  callable c -> run c = Some (Returned after r) ->
  (difference_max < Z.of_nat (binder_peak (goal c)) * object_size (machine c) binders)%Z ->
  forall v, verdict_of r <> Publishes v.
Proof.
  intros c after r Call Run TooLarge v Publish.
  exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ TooLarge (proj1 (published_capacity c after r v Call Run Publish)))).
Qed.
