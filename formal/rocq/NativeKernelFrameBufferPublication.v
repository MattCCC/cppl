(* Invert a completed publication. The depth test and the admission of
   every traversed binder follow from the execution. The evidence below
   the prefix checks with precisely those variables in scope. *)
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
  NativeKernelDepth KernelEntry NativeObligations NativeKernelSoundness NativeKernelAcceptance.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma checked_body : forall ts ds L G Q e k,
  valid (signature_of ds) G (quantified ts Q) = true ->
  evid_of_native (introductions ts e) = Some k ->
  checks ds L G [] (quantified ts Q) k ->
  valid (signature_of ds) (scope_after ts G) Q = true /\
  exists b, evid_of_native e = Some b /\ checks ds L (scope_after ts G) [] Q b.
Proof.
  induction ts as [|T ts IH]; intros ds L G Q e k Good Decode Check.
  - split; [exact Good|now exists k].
  - cbn [introductions evid_of_native] in Decode. rewrite type_of_encoded in Decode.
    destruct (evid_of_native (introductions ts e)) as [b|] eqn:Inner; [|discriminate].
    injection Decode as <-. cbn [quantified valid] in Good. apply Bool.andb_true_iff in Good as [_ OK].
    rewrite scope_cons. eapply IH; [exact OK|exact Inner|].
    destruct Check as [l Test]. exists l. intros l' Le. specialize (Test _ Le).
    cbn [chk quantified] in Test. rewrite ty_eqb_refl in Test. exact Test.
Qed.

Definition supported_call c P :=
  context_fits (definitions c) /\ limits_fit (limits c) /\
  (Z.of_nat (max_term_depth (limits c)) < 4294967295)%Z /\
  prop_fits P /\ fits_evid (evidence c).

Lemma published_inputs : forall (under_ok : forall E, check_under_at E) c after r v,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes v ->
  exists P k, v = enc_of_prop P /\ goal c = native_of_prop P /\ supported_call c P /\
    evid_of_native (evidence c) = Some k /\ valid (signature_of (definitions c)) [] P = true /\
    checks (definitions c) (limits c) [] [] P k.
Proof.
  intros under_ok c after r v (B & Ctx & A & G & K & D & R1 & R2 & R3 & R4) Run Verdict.
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  unfold run in Run. destruct c as [E low dep [M n] ds rev C P e L a b u d].
  cbn [machine depth before definitions revision goal evidence limits context_argument goal_argument
    evidence_argument limits_argument memory next] in *.
  destruct (check_replayable type_of_ok describe_kind_holds under_ok E a b u d ds rev P e L M n
    B R1 R2 R3 R4 A G K D) as [o [[N More] Post]].
  pose proof (kernel_deeper _ _ _ _ _ (Nat.max dep N) _ (Nat.le_max_l _ _) Run) as Eq.
  rewrite (More _ (Nat.le_max_r _ _)) in Eq. injection Eq as ->.
  destruct Post as [_ [_ [(val & Q & k & -> & Accepted & -> & Decode & Good & Checked & Bound)|[z ->]]]];
    [|discriminate].
  rewrite (verdict_accepted _ _ _ _ _ Accepted) in Verdict. injection Verdict as <-.
  exists Q, k. split; [reflexivity|]. split; [reflexivity|]. split.
  - exact (conj R1 (conj R4 (conj Bound (conj (proj1 (prop_fits_iff Q) R2) R3)))).
  - exact (conj Decode (conj Good Checked)).
Qed.

Definition sound_goal c P :=
  model_accepts c P /\
  forall M : model (model_context c), Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.

Lemma checked_sound : forall c P k, callable c -> goal c = native_of_prop P ->
  valid (signature_of (definitions c)) [] P = true ->
  evid_of_native (evidence c) = Some k ->
  checks (definitions c) (limits c) [] [] P k -> sound_goal c P.
Proof.
  intros c P k [_ [Ctx _]] Goal Good Decode Test.
  destruct (checked_in_context _ _ _ _ Good Test _ Ctx) as [l Check].
  specialize (Check l (le_n l)). split.
  - split; [exact Goal|]. exists k, (S (max_term_depth (limits c))), l.
    split; [rewrite <- evidence_entry; symmetry; now apply encoded_evid|exact Check].
  - intros M. eapply kernel_check_at_normal_sound; [exact check_certificate_sound|exact Check].
Qed.
