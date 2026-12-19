(* Type-query choices for initial validation and validation inside the
   evidence are independent. Recursion budgets come from live objects. *)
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
  NativeKernelInitializedQueries NativeKernelBranchPublication NativeKernelQueryPublication NativeKernelDepth
  NativeKernelUniversalPublication NativeKernelNestedQueries NativeKernelLiveEntry NativeKernelArgumentOwners.
Import ListNotations.
Local Open Scope nat_scope.

Definition system_check linear pick tables traversal choices queries inner validate bind types c :=
  kernel_body (machine c) (both_guards (machine c)
    (initialized_queries (machine c) queries validate types)
    (initialized_system (machine c) pick tables traversal choices inner linear bind types)) entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Definition live_check := system_check None.

Lemma supplied_decision : forall c, supplied c -> forall op,
  pure op (memory (before c)) (next (before c))
    (decided (definitions c) (revision c) (limits c) (goal c) (evidence c)) only_allocation ->
  exists o, ends op (before c) o /\ public_exit c o.
Proof.
  intros c Call op [o [Run Post]]. exists o. split.
  - destruct (before c). exact Run.
  - destruct o as [t r|t x| |]; try contradiction.
    all: destruct Post as [Store [Time Out]]; split; [now apply retain_supplied|]; split; [exact Time|].
    + now apply universal_decision.
    + exact Out.
Qed.

Theorem system_supplied : forall c, supplied c ->
  forall linear pick tables traversal choices queries inner validate bind types,
  exists o, ends (system_check linear pick tables traversal choices queries inner validate bind types c)
    (before c) o /\ public_exit c o.
Proof.
  intros c Call linear pick tables traversal choices queries inner validate bind types.
  apply supplied_decision; [exact Call|].
  pose proof Call as (B & A & G & K & D & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  destruct (before c) as [M n] eqn:Entry. cbn [memory next] in B |- *.
  eapply pure_weaken; [exact (checked_entry (initialized_queries (machine c) queries validate types)
    (initialized_system (machine c) pick tables traversal choices inner linear bind types) (machine c)
    _ _ _ _ _ (revision c) _ (evidence c) _ M n
    (queries_at_zero (machine c) queries validate types (goal c))
    (system_at_zero _ _ _ _ _ _ _ _ _ _) B R1 R2 R3 R4 A G K D)| |auto].
  intros r [(v & Q & k & R & Accept & Goal & Decode & Good & Checked & _)|Reject]; [|now right].
  left. exists v,Q,k. split; [exact R|]. split; [exact Accept|]. split; [exact Goal|].
  split; [rewrite <- evidence_entry; symmetry; now apply encoded_evid|now apply checked_in_context].
Qed.

Theorem live_supplied : forall c, supplied c ->
  forall pick tables traversal choices queries inner validate bind types,
  exists o, ends (live_check pick tables traversal choices queries inner validate bind types c)
    (before c) o /\ public_exit c o.
Proof. intros c Call. exact (system_supplied c Call None). Qed.

Theorem live_exit : forall c, callable c ->
  forall pick tables traversal choices queries inner validate bind types,
  exists o, ends (live_check pick tables traversal choices queries inner validate bind types c)
    (before c) o /\ public_exit c o.
Proof. intros c Call. exact (live_supplied _ (proj1 (proj1 (split_call c) Call))). Qed.

Theorem completed_system_check : forall c, supplied c ->
  forall linear pick tables traversal choices queries inner validate bind types o,
  ends (system_check linear pick tables traversal choices queries inner validate bind types c) (before c) o ->
  public_exit c o /\ o <> Undefined /\ o <> Terminated.
Proof.
  intros c Call linear pick tables traversal choices queries inner validate bind types o [D Run].
  destruct (system_supplied c Call linear pick tables traversal choices queries inner validate bind types)
    as [out [[K Later] Safe]].
  specialize (Later (D+K) ltac:(lia)). rewrite Run in Later by lia. injection Later as <-.
  split; [exact Safe|]. split; intros ->; exact Safe.
Qed.

Theorem completed_live_check : forall c, callable c ->
  forall pick tables traversal choices queries inner validate bind types o,
  ends (live_check pick tables traversal choices queries inner validate bind types c) (before c) o ->
  public_exit c o /\ o <> Undefined /\ o <> Terminated.
Proof.
  intros c Call. exact (completed_system_check c (proj1 (proj1 (split_call c) Call)) None).
Qed.

Theorem live_publication : forall c, callable c ->
  forall pick tables traversal choices queries inner validate bind types t r published,
  ends (live_check pick tables traversal choices queries inner validate bind types c) (before c) (Returned t r) ->
  verdict_of r = Publishes published ->
  caller_intact c t /\ r = acceptance_value c /\ published = enc_prop (goal c) /\
  exists P k, goal c = native_of_prop P /\ evidence c = native_of_evid k /\
    forall C, context_of (definitions c) C ->
      (exists l, forall l', l <= l' ->
        kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
      forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros c Call pick tables traversal choices queries inner validate bind types t r p Run Published.
  destruct (completed_live_check c Call _ _ _ _ _ _ _ _ _ _ Run) as [Safe _].
  destruct (exact_publication _ _ _ _ Safe Published) as [Value [Goal _]].
  split; [exact (proj1 Safe)|]. split; [exact Value|]. split; [exact Goal|].
  destruct Safe as [_ [_ [No|(P & k & v & _ & _ & G & K & _ & Replay)]]]; [congruence|].
  now exists P,k.
Qed.
