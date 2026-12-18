(* Recover the guard and constructor executions in the caller's store,
   both on the published run and after any storage rescheduling which
   returns normally. A storage exception leaves no continuation. *)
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
  NativeKernelFrameBufferJoined NativeKernelAllocationAgreement NativeKernelFrameBufferChoice
  NativeKernelFrameBufferPolicy NativeKernelAllocationReplay NativeKernelPublicTrace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Definition public_execution c :=
  entry_trace (machine c) (memory (before c)) (next (before c))
    (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c)
    (definitions c) (revision c) (goal c) (evidence c) (limits c).

Definition public_entry c := kernel (machine c) entry_point
  [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Lemma extract_execution : forall (under_ok : forall E, check_under_at E) c after r v,
  callable c -> ends (public_entry c) (before c) (Returned after r) ->
  verdict_of r = Publishes v -> public_execution c.
Proof.
  intros under_ok c after r v (B & Ctx & A & G & K & D & R1 & R2 & R3 & R4) [d Run] Verdict.
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  unfold public_entry in Run. unfold public_execution. destruct c as [E low dep [M n] ds rev C P e L a b u h].
  cbn [machine before definitions revision goal evidence limits context_argument goal_argument
    evidence_argument limits_argument memory next] in *.
  destruct (check_trace type_of_ok describe_kind_holds under_ok E a b u h ds rev P e L M n
    B R1 R2 R3 R4 A G K D) as [o [[N More] Post]].
  pose proof (Run (Nat.max d N) (Nat.le_max_l _ _)) as Eq.
  rewrite (More _ (Nat.le_max_r _ _)) in Eq. injection Eq as ->.
  destruct Post as [_ [_ [(val & -> & _ & Trace)|[z ->]]]]; [exact Trace|discriminate].
Qed.

Definition replay_execution c after r f :=
  wp (entry_on c f)
    (fun t a => t = after /\ a = r /\ caller_intact c t /\ public_execution (scheduled_call c f))
    (fun t x => caller_intact c t /\ only_allocation x /\ failure_of (scheduled (machine c) f) x)
    (before c).

Lemma replay_passed : forall (under_ok : forall E, check_under_at E) c after r v f,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  replay_execution c after r f.
Proof.
  intros under_ok c after r v f Call Run Verdict.
  destruct (replay_public c after r f Call Run) as [o [Stop H]].
  exists o. split; [exact Stop|]. destruct o as [t a| | |]; try exact H.
  destruct H as [-> [-> Keep]]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Keep|].
  exact (extract_execution under_ok _ _ _ _ (scheduled_callable _ f Call) Stop Verdict).
Qed.

Theorem published_execution : forall c after r v,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  public_execution c /\ (forall f, replay_execution c after r f) /\
  exists P ts Q e,
    v = enc_of_prop P /\ goal c = native_of_prop P /\
    peel P (evidence c) (S (max_term_depth (limits c))) = (ts, Q, e) /\
    P = quantified ts Q /\ evidence c = introductions ts e /\
    one_policy (machine c) (definitions c) (revision c) (limits c) ts Q e /\
    sound_goal c P.
Proof.
  intros c after r v Call Run Verdict. split.
  - eapply extract_execution; [exact check_under_holds | exact Call | | exact Verdict].
    exists (depth c). intros d Le. exact (kernel_deeper _ _ _ _ _ d _ Le Run).
  - split.
    + intros f. exact (replay_passed check_under_holds c after r v f Call Run Verdict).
    + exact (published_policy c after r v Call Run Verdict).
Qed.
