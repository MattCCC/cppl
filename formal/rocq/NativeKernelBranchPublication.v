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
  NativeKernelInitializedValidator NativeKernelCombinedEntry NativeKernelBranchOrder NativeKernelBranchEvidence NativeKernelBranchEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition check_with_validator validator pick tables traversal choices bind types h c :=
  kernel_body (machine c) (both_guards (machine c)
    validator
    (initialized_branch (machine c) pick tables traversal choices h bind types)) entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Lemma publish_on_validation : forall c, callable c ->
  forall validator, validation_at_zero validator (goal c) ->
  forall pick tables traversal choices bind types extra, let h := native_evid_size (evidence c) + extra in
  wp (check_with_validator validator pick tables traversal choices bind types h c) (safely_checked c)
    (fun t x => caller_intact c t /\ next (before c) <= next t /\ only_allocation x)
    (before c).
Proof.
  intros c Call validator Valid pick tables traversal choices bind types extra h.
  assert (Height : native_evid_size (evidence c) <= h) by (unfold h; lia).
  pose proof (every_branch_frame type_of_ok normalizer describe_kind_holds describe_in_context_holds
    arithmetic_system_ok refutes_spec (machine c) pick tables traversal choices h) as Frames.
  pose proof (chosen_case type_of_ok normalizer describe_kind_holds describe_in_context_holds
    arithmetic_system_ok refutes_spec (machine c) pick tables traversal choices _ h Frames (evidence c) Height) as Root.
  pose proof Call as (B & Ctx & A & G & K & D & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  unfold check_with_validator, safely_checked. destruct (before c) as [M n] eqn:Entry.
  cbn [memory next] in B.
  eapply wp_mono; [exact (checked_entry validator
    (initialized_branch (machine c) pick tables traversal choices h bind types) (machine c)
    _ _ _ _ _ (revision c) _ (evidence c) _ M n
    Valid (branch_at_zero _ _ _ _ _ _ _ _ _ Root) B R1 R2 R3 R4 A G K D)| |].
  - intros t r [Store [Time Verdict]]. split; [apply retained_all; [exact Call|now rewrite Entry]|].
    split; [exact Time|].
    pose proof (ordered_outcome _ _ Call Verdict) as Safe.
    exact (conj Safe (excludes_falsity c r Safe)).
  - intros t x [Store [Time Fail]]. split; [apply retained_all; [exact Call|now rewrite Entry]|].
    exact (conj Time Fail).
Qed.

Definition branch_check pick tables traversal choices validate bind types h c :=
  check_with_validator (initialized_validator (machine c) validate types)
    pick tables traversal choices bind types h c.

Theorem branch_publication : forall c, callable c ->
  forall pick tables traversal choices validate bind types extra, let h := native_evid_size (evidence c) + extra in
  wp (branch_check pick tables traversal choices validate bind types h c) (safely_checked c)
    (fun t x => caller_intact c t /\ next (before c) <= next t /\ only_allocation x)
    (before c).
Proof.
  intros c Call pick tables traversal choices validate bind types extra.
  exact (publish_on_validation c Call _
    (validation_from_order type_of_ok describe_kind_holds _ _ _ (validator_order (machine c) validate types))
    pick tables traversal choices bind types extra).
Qed.
