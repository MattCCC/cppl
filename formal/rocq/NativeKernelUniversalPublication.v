(* Keep the original evidence, exact published value and the replay
   for every compatible context together. This covers the captured
   entry at every depth and the scheduled entry at completion. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes NativeKernelUnder NativeKernelValidation
  NativeKernelRefutes NativeKernelContextAgreement KernelEntry NativeObligations NativeKernelSoundness
  NativeCxxPlatform NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelAcceptance NativeKernelSelectedGuard NativeKernelOrderedEntry NativeKernelOrderedPublication NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelRecursiveEntry NativeKernelRecursiveEvidence NativeKernelFacts
  NativeKernelRepresentation NativeKernelCheckRefinement NativeKernelFrameBufferPublication
  NativeKernelRecursivePublication NativeKernelFrameWalks NativeKernelRoutedEvidence NativeKernelRoutedPublication
  NativeCxxOperands NativeCxxParameterCell NativeCxxParameterOrder NativeKernelGuardParameters
  NativeKernelGuardBindingOrder NativeKernelInterleavedGuards NativeKernelCombinedBindings NativeKernelInitializedRoot
  NativeKernelInitializedValidator NativeKernelCombinedEntry NativeKernelBranchOrder NativeKernelBranchEvidence NativeKernelBranchEntry
  NativeKernelInitializedQueries NativeKernelBranchPublication NativeKernelQueryPublication NativeKernelDepth.
Import ListNotations.
Local Open Scope nat_scope.

Definition universal_result (c : call) (r : rv) : Prop :=
  verdict_of r = Refuses \/
  exists P k v,
    r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true v) /\
    accepted P (revision c) v /\ goal c = native_of_prop P /\
    evidence c = native_of_evid k /\ verdict_of r = Publishes (enc_prop (goal c)) /\
    forall C, context_of (definitions c) C ->
      (exists l, forall l', l <= l' ->
        kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
      forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.

Lemma universal_decision : forall c r,
  decided (definitions c) (revision c) (limits c) (goal c) (evidence c) r ->
  universal_result c r.
Proof.
  intros c r [(v & P & k & -> & A & G & E & Test)|(v & ->)]; [|now left].
  right. exists P,k,v. split; [reflexivity|]. split; [exact A|]. split; [exact G|].
  split; [exact E|]. split; [rewrite G; exact (verdict_accepted _ _ _ _ _ A)|].
  intros C Compatible. specialize (Test C Compatible). split; [exact Test|].
  destruct Test as [fuel Checked]. intros M. eapply kernel_check_at_normal_sound;
    [exact check_certificate_sound|exact (Checked fuel (le_n fuel))].
Qed.

Definition public_exit (c : call) (o : outcome state rv) :=
  match o with
  | Returned t r =>
      caller_intact c t /\ next (before c) <= next t /\ universal_result c r
  | Raised t x =>
      caller_intact c t /\ next (before c) <= next t /\ only_allocation x
  | Undefined | Terminated => False
  end.

Lemma public_decision : forall c, callable c -> forall op,
  pure op (memory (before c)) (next (before c))
    (decided (definitions c) (revision c) (limits c) (goal c) (evidence c)) only_allocation ->
  exists o, ends op (before c) o /\ public_exit c o.
Proof.
  intros c Call op [o [Run Post]]. exists o. split.
  - destruct (before c). exact Run.
  - destruct o as [t r|t x| |]; try contradiction.
    all: destruct Post as [Store [Time Out]]; split; [now apply retained_all|]; split; [exact Time|].
    + now apply universal_decision.
    + exact Out.
Qed.

Definition public_entry c := kernel (machine c) entry_point
  [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Theorem captured_exit : forall c, callable c ->
  exists o, ends (public_entry c) (before c) o /\ public_exit c o /\
    (forall depth result, public_entry c depth (before c) = Some result -> result = o) /\
    (forall t x, o = Raised t x -> failure_of (machine c) x).
Proof.
  intros c Call. pose proof Call as (B & Context & A & G & P & L & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  assert (S : forall s, s = before c -> State (memory s) (next s) = before c).
  { intros [M n] <-. reflexivity. }
  rewrite <- (S _ eq_refl) in A,G,P,L.
  destruct (public_decision c Call (public_entry c)
    (check_holds (machine c) _ _ _ _ _ (revision c) _ _ _ _ _ B R1 R2 R3 R4 A G P L))
    as [o [[N Run] Safe]].
  exists o. split; [exists N; exact Run|]. split; [exact Safe|]. split.
  - intros d result Done. unfold public_entry in *.
    pose proof (kernel_deeper _ _ _ _ _ (Nat.max d N) _ (Nat.le_max_l _ _) Done) as Later.
    rewrite Run in Later by lia. now injection Later.
  - intros t x ->. destruct Safe as [_ [_ Failure]].
    eapply failure_caused; [exact (Run N (le_n N))|exact Failure].
Qed.

(* The binding order, type queries in validation and the recursive
   evidence schedules are independent choices. *)
Theorem scheduled_exit : forall c, callable c ->
  forall pick tables traversal choices queries validate bind types extra,
  let h := native_evid_size (evidence c) + extra in
  exists o, ends (query_check pick tables traversal choices queries validate bind types h c)
    (before c) o /\ public_exit c o.
Proof.
  intros c Call pick tables traversal choices queries validate bind types extra h.
  apply public_decision; [exact Call|].
  assert (Height : native_evid_size (evidence c) <= h) by (unfold h; lia).
  pose proof (every_branch_frame type_of_ok normalizer describe_kind_holds describe_in_context_holds
    arithmetic_system_ok refutes_spec (machine c) pick tables traversal choices h) as Frames.
  pose proof (chosen_case type_of_ok normalizer describe_kind_holds describe_in_context_holds
    arithmetic_system_ok refutes_spec (machine c) pick tables traversal choices _ h Frames (evidence c) Height) as Root.
  pose proof Call as (B & Ctx & A & G & K & D & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  destruct (before c) as [M n] eqn:Entry. cbn [memory next] in B |- *.
  eapply pure_weaken; [exact (checked_entry (initialized_queries (machine c) queries validate types)
    (initialized_branch (machine c) pick tables traversal choices h bind types) (machine c)
    _ _ _ _ _ (revision c) _ (evidence c) _ M n
    (queries_at_zero (machine c) queries validate types (goal c))
    (branch_at_zero _ _ _ _ _ _ _ _ _ Root) B R1 R2 R3 R4 A G K D)| |auto].
  intros r [(v & Q & k & R & Accept & Goal & Decode & Good & Checked & _)|Reject]; [|now right].
  left. exists v,Q,k. split; [exact R|]. split; [exact Accept|]. split; [exact Goal|].
  split; [rewrite <- evidence_entry; symmetry; now apply encoded_evid|now apply checked_in_context].
Qed.

(* Both schedules may allocate at different points. If they publish,
   even the revision and the entire Acceptance object must agree. *)
Definition acceptance_value c :=
  RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true
    (VObj C_Acceptance [(F_proposition_, enc_prop (goal c));
      (F_revision, VShared (revision c)); (F_valid, VBool true)])).

Lemma exact_publication : forall c t r published,
  public_exit c (Returned t r) -> verdict_of r = Publishes published ->
  r = acceptance_value c /\ published = enc_prop (goal c) /\
  exists P, goal c = native_of_prop P /\
    forall C, context_of (definitions c) C ->
      forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros c t r published [_ [_ [No|(P & k & v & Return & Value & Goal & _ & Exact & Sound)]]] V;
    [congruence|].
  split; [unfold acceptance_value; rewrite Goal, Return, Value; reflexivity|].
  split; [congruence|]. exists P. split; [exact Goal|].
  intros C Context. exact (proj2 (Sound C Context)).
Qed.

Theorem mixed_publications : forall c, callable c ->
  forall pick tables traversal choices queries validate bind types extra,
  let h := native_evid_size (evidence c) + extra in
  let scheduled := query_check pick tables traversal choices queries validate bind types h c in
  forall t r p u v q,
    run c = Some (Returned t r) -> verdict_of r = Publishes p ->
    ends scheduled (before c) (Returned u v) -> verdict_of v = Publishes q ->
    r = v /\ p = q /\ p = enc_prop (goal c) /\
    caller_intact c t /\ caller_intact c u /\
    exists P, goal c = native_of_prop P /\
      forall C, context_of (definitions c) C ->
        forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros c Call pick tables traversal choices queries validate bind types extra h scheduled
    t r p u v q Run Published [N Done] Also.
  destruct (captured_exit _ Call) as [o [_ [Safe [Unique _]]]].
  specialize (Unique _ _ Run). subst o.
  destruct (scheduled_exit _ Call pick tables traversal choices queries validate bind types extra)
    as [o [[K Later] Ordered]].
  change (forall d, K <= d -> scheduled d (before c) = Some o) in Later.
  specialize (Later (N+K) ltac:(lia)). rewrite Done in Later by lia. injection Later as <-.
  destruct (exact_publication _ _ _ _ Safe Published) as [A [B Proof]].
  destruct (exact_publication _ _ _ _ Ordered Also) as [D [E _]].
  split; [congruence|]. split; [congruence|]. split; [exact B|].
  exact (conj (proj1 Safe) (conj (proj1 Ordered) Proof)).
Qed.

Theorem reachable_public_exit : forall c, callable c ->
  forall d o, public_entry c d (before c) = Some o ->
  public_exit c o /\ o <> Undefined /\ o <> Terminated /\
  (forall t x, o = Raised t x -> failure_of (machine c) x).
Proof.
  intros c Call d o Done. destruct (captured_exit c Call) as [z [_ [Safe [Unique Cause]]]].
  rewrite (Unique d o Done). split; [exact Safe|]. split; [intros ->; exact Safe|].
  split; [intros ->; exact Safe|exact Cause].
Qed.
