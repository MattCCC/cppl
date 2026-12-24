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
From CppL Require Import NativeKernelBufferPointers NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident NativeKernelBufferAccess NativeKernelBufferMapped NativeKernelBufferLedger.
From CppL Require Import NativeKernelBufferStacks NativeKernelBufferStackAccess NativeKernelBufferProjection NativeKernelStackBacking.
From CppL Require Import NativeKernelStackImage NativeKernelBufferStackRoom.
From CppL Require Import NativeKernelStackRetention NativeKernelStackUnwind NativeKernelPublicCapacity.
From CppL Require Import NativeKernelStackCheckpoint NativeKernelStackReturn.
From CppL Require Import NativeKernelStackNested.
From CppL Require Import NativeKernelStackSecond NativeKernelStackValidation NativeKernelStackReused NativeKernelStackPolicy.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition physical_handoff c ts Q e :=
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
    physical_reuse E (definitions c) (limits c) ctx w h q k lim V ts Q e.


Theorem handoff_storage : forall c ts Q e,
  handoff c ts Q e -> physical_handoff c ts Q e.
Proof.
  intros * Run. unfold handoff in Run. unfold physical_handoff.
  destruct Run as (N & l & w & ctx & q & k & lim & g & m & r & gl & ga & last & a &
    Params & Inspected & Early & Late & Val & Pass & Live & Checked & A & Replays & Reused).
  exists N,l,w,ctx,q,k,lim,g,m,r,gl,ga,last,a.
  exact (conj Params (conj Inspected (conj Early (conj Late (conj Val (conj Pass
    (conj Live (conj Checked (conj A (conj Replays (reused_storage _ _ _ _ _ _ _ _ _ _ _ _ _ Reused))))))))))).
Qed.

Definition physical_publication c after r v :=
  public_execution c /\ (forall f, replay_execution c after r f) /\
  fits_storage (machine c) binders (binder_peak (goal c)) /\
  exists P ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    physical_policy (machine c) (definitions c) (revision c) (limits c) ts Q e /\
    physical_handoff c ts Q e /\ sound_goal c P.

Theorem published_physical : forall c after r v,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  physical_publication c after r v.
Proof.
  intros * Call Run Pub.
  destruct (published_execution _ _ _ _ Call Run Pub)
    as (Trace & Replays & P & ts & Q & e & Val & Goal & Peel & Eq & Ev & Policy & Sound).
  destruct (published_capacity _ _ _ _ Call Run Pub)
    as (Fit & P' & ts' & Q' & e' & _ & Goal' & Peel' & _ & _ & Hand & _).
  assert (Same : P = P') by (apply native_prop_injective; rewrite <- Goal, <- Goal'; reflexivity).
  subst P'. rewrite Peel in Peel'. injection Peel' as <- <- <-.
  split;[exact Trace|]. split;[exact Replays|]. split;[exact Fit|]. exists P,ts,Q,e.
  exact (conj Val (conj Goal (conj Peel (conj Eq (conj Ev
    (conj (one_policy_storage _ _ _ _ _ _ _ Policy)
      (conj (handoff_storage _ _ _ _ Hand) Sound))))))).
Qed.
