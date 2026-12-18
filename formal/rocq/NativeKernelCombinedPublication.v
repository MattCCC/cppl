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
  NativeKernelInitializedValidator NativeKernelCombinedEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition combined_check pick tables traversal validate bind types h c :=
  kernel_body (machine c) (both_guards (machine c)
    (initialized_validator (machine c) validate types)
    (initialized_root (machine c) pick tables traversal h bind types)) entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Theorem combined_publication : forall c, callable c ->
  forall pick tables traversal validate bind types extra, let h := native_evid_size (evidence c) + extra in
  wp (combined_check pick tables traversal validate bind types h c) (safely_checked c)
    (fun t x => caller_intact c t /\ next (before c) <= next t /\ only_allocation x)
    (before c).
Proof.
  intros c Call pick tables traversal validate bind types extra h.
  assert (Height : native_evid_size (evidence c) <= h) by (unfold h; lia).
  pose proof (every_routed_frame type_of_ok normalizer describe_kind_holds describe_in_context_holds
    arithmetic_system_ok refutes_spec (machine c) pick tables traversal (S h)) as Frames.
  pose proof Call as (B & Ctx & A & G & K & D & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  unfold combined_check, safely_checked. destruct (before c) as [M n] eqn:Entry.
  cbn [memory next] in B.
  eapply wp_mono; [exact (combined_entry_replayable type_of_ok describe_kind_holds
    (initialized_validator (machine c) validate types)
    (initialized_root (machine c) pick tables traversal h bind types) (machine c)
    _ _ _ _ _ (revision c) _ (evidence c) _ M n
    (validator_order _ _ _) (initialized_at_zero _ _ _ _ _ _ _ _ (Frames (evidence c) ltac:(lia))) B R1 R2 R3 R4 A G K D)| |].
  - intros t r [Store [Time Verdict]]. split; [apply retained_all; [exact Call|now rewrite Entry]|].
    split; [exact Time|].
    pose proof (ordered_outcome _ _ Call Verdict) as Safe.
    exact (conj Safe (excludes_falsity c r Safe)).
  - intros t x [Store [Time Fail]]. split; [apply retained_all; [exact Call|now rewrite Entry]|].
    exact (conj Time Fail).
Qed.
