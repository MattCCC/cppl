(* Replay the entire validation stack and then the matching universal
   introductions on one source heap. The latter use the original
   check_under arguments and checker clock. *)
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
  NativeKernelBinderTraversal NativeKernelBinderWindows NativeKernelBinderHistory NativeKernelBinderBuffers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition buffer_execution c ts Q e :=
  let E := machine c in
  let L := limits c in
  let P := quantified ts Q in
  let cap := binder_peak (native_of_prop P) in
  let p := input_slot 4 in
  let base := fresh_checker (definitions c) (revision c) L P (evidence c) in
  exists N l w ctx q k lim g m r gl ga last a,
    parameters (memory (before c)) (next (before c))
      (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c)
      (definitions c) (revision c) (goal c) (evidence c) L N l ctx q k lim /\
    inspected E N (S l) w ctx q k lim /\
    ends (kernel E (check_function "validate_proposition" 0)
      [RLoc ctx; RLoc (at_cell w); RLoc q; RLoc lim; RVal (VInt (KI 32) 0)])
      (State (local_frame N w 0) (S w)) (Returned (State (local_frame N w g) m) r) /\
    passed r /\
    let h := S m in
    let V := evidence_frame N w (S g) h 0 in
    let t := State (evidence_frame N w gl h ga) last in
    ends (kernel E (check_function "check_under" 0) (under_args ctx w h q k lim)) (State V (S h)) (Returned t a) /\
    passed a /\
    (forall f, rescheduled_under E ctx w h q k lim V t a f) /\
    wp (binder_pass E P)
      (fun s _ =>
        matched E 0 1 p (traversal P []) (fresh_source P) 5 base 6 [] cap s None /\
        wp (clear_source E)
          (fun s' _ => s' = s /\
            wp (clear_checker E w)
              (fun v _ => v = State (local_frame N w (S g)) h)
              (fun _ _ => False) (State (local_frame N w g) h) /\
            stacks_at E s' (State V (S h)) w h [] [] cap 0 /\
            wp (source_layers E ts p)
              (fun u _ => nested_run E (definitions c) L [] [] (RLoc ctx) (RLoc lim) w h V (S h)
                ts cap 0 p q k Q e 0 (next s') u)
              (stopped_at E w h ts [] [] cap 0 p q Q (next s') V (S h)) s')
          (fun _ _ => False) s)
      (fun s x => matched E 0 1 p (traversal P []) (fresh_source P) 5 base 6 [] cap s (Some x))
      (State (fresh_source P) 5).

Lemma use_retained_array : forall c ts Q e,
  handoff c ts Q e -> prop_fits (quantified ts Q) -> fits_evid (introductions ts e) ->
  length ts <= S (max_term_depth (limits c)) -> buffer_execution c ts Q e.
Proof.
  intros c ts Q e (N & l & w & ctx & q & k & lim & g & m & r & gl & ga & last & a &
    Params & Inspected & _ & _ & Validate & Yes & Inputs & Check & Pass & Rerun & _) Fit Ready Depth.
  destruct Inputs as [Start [AQ [AK [Read [ProofRead _]]]]].
  exists N, l, w, ctx, q, k, lim, g, m, r, gl, ga, last, a.
  split; [exact Params|]. split; [exact Inspected|]. split; [exact Validate|]. split; [exact Yes|].
  split; [exact Check|]. split; [exact Pass|]. split; [exact Rerun|].
  eapply wp_mono; [exact (binder_buffers (machine c) _ (revision c) _ _ (evidence c) N w g m
    (RLoc ctx) (RLoc lim) Fit Start)| |auto].
  intros [M n] val [Trace [Bound [Obj [Parent Clear]]]]. split; [exact Trace|].
  eapply wp_mono; [exact Clear| |auto].
  intros s' _ [-> [Reset Live]]. split; [reflexivity|]. split; [exact Reset|]. split; [exact Live|].
  exact (nested_check (machine c) _ _ [] [] (RLoc ctx) (RLoc lim) w (S m) _ _ ts _ 0
    (input_slot 4) q k Q e 0 M n Start Bound Live Obj AQ AK Parent Read ProofRead Fit Ready Depth).
Qed.

Theorem published_buffers : forall c after r v,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  fits_storage (machine c) binders (binder_peak (goal c)) /\
  exists P ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts, Q, e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    buffer_execution c ts Q e /\ sound_goal c P.
Proof.
  intros c after r v Call Run Verdict.
  destruct (published_capacity c after r v Call Run Verdict)
    as (Space & P & ts & Q & e & Value & Goal & Prefix & Eq & Ev & Entry & Sound).
  split; [exact Space|]. exists P, ts, Q, e.
  split; [exact Value|]. split; [exact Goal|]. split; [exact Prefix|].
  split; [exact Eq|]. split; [exact Ev|]. split; [|exact Sound].
  destruct Call as (_ & _ & _ & _ & _ & _ & _ & G & K & _).
  apply lies_representable, prop_fits' in G. apply lies_representable, evidence_fits in K.
  rewrite Goal, Eq in G. rewrite Ev in K.
  destruct (peel_exact _ _ _ _ _ _ Prefix) as [_ [_ [_ Depth]]].
  exact (use_retained_array _ _ _ _ Entry (proj1 (prop_fits_iff _) G) K Depth).
Qed.
