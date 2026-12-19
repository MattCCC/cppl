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
  NativeKernelUniversalPublication NativeKernelNestedQueries NativeKernelLiveEntry.
Import ListNotations.
Local Open Scope nat_scope.

Definition live_check pick tables traversal choices queries inner validate bind types c :=
  kernel_body (machine c) (both_guards (machine c)
    (initialized_queries (machine c) queries validate types)
    (initialized_nested (machine c) pick tables traversal choices inner bind types)) entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Theorem live_exit : forall c, callable c ->
  forall pick tables traversal choices queries inner validate bind types,
  exists o, ends (live_check pick tables traversal choices queries inner validate bind types c)
    (before c) o /\ public_exit c o.
Proof.
  intros c Call pick tables traversal choices queries inner validate bind types.
  apply public_decision; [exact Call|].
  pose proof Call as (B & Ctx & A & G & K & D & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  destruct (before c) as [M n] eqn:Entry. cbn [memory next] in B |- *.
  eapply pure_weaken; [exact (checked_entry (initialized_queries (machine c) queries validate types)
    (initialized_nested (machine c) pick tables traversal choices inner bind types) (machine c)
    _ _ _ _ _ (revision c) _ (evidence c) _ M n
    (queries_at_zero (machine c) queries validate types (goal c))
    (nested_at_zero _ _ _ _ _ _ _ _ _) B R1 R2 R3 R4 A G K D)| |auto].
  intros r [(v & Q & k & R & Accept & Goal & Decode & Good & Checked & _)|Reject]; [|now right].
  left. exists v,Q,k. split; [exact R|]. split; [exact Accept|]. split; [exact Goal|].
  split; [rewrite <- evidence_entry; symmetry; now apply encoded_evid|now apply checked_in_context].
Qed.

Theorem completed_live_check : forall c, callable c ->
  forall pick tables traversal choices queries inner validate bind types o,
  ends (live_check pick tables traversal choices queries inner validate bind types c) (before c) o ->
  public_exit c o /\ o <> Undefined /\ o <> Terminated.
Proof.
  intros c Call pick tables traversal choices queries inner validate bind types o [D Run].
  destruct (live_exit c Call pick tables traversal choices queries inner validate bind types)
    as [out [[K Later] Safe]].
  specialize (Later (D+K) ltac:(lia)). rewrite Run in Later by lia. injection Later as <-.
  split; [exact Safe|]. split; intros ->; exact Safe.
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
