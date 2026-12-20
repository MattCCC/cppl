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
  NativeKernelUniversalPublication NativeKernelNestedQueries NativeKernelLiveEntry NativeKernelArgumentOwners
  NativeKernelSystemFrame NativeKernelMemoryEntry NativeKernelPublicStack NativeKernelLivePublication
  NativeKernelNormalizerWrapper NativeKernelScheduledNormalizer NativeKernelNormalEntry
  NativeKernelArithmeticNormalizer NativeKernelNormalPublication NativeKernelConfiguredEntry
  NativeKernelDivisionOrders NativeKernelFitsOrders NativeKernelIntegerOrders NativeKernelExchangeOrder
  NativeKernelNormalizationLeaves NativeKernelComparisonMoves NativeKernelFloatSchedule
  NativeKernelNormalizerTargets NativeKernelNormalizerStep NativeKernelNormalizerComposite NativeKernelNormalizerFrames
  NativeKernelPrimitive NativeKernelNumericResults NativeKernelPrimitiveTypes NativeKernelRoundedAll NativeKernelRoundingPublication NativeKernelSignOrders.
Import ListNotations.
Local Open Scope nat_scope.

(* The integer and floating callbacks both descend through the actual
   normalization frames. Comparison choices are lists, one per nested
   level, while each floating frame has its own rounding policy. *)
Definition joint_normalize comparisons rnd (plan : schedule) :=
  normalize_call (fun E => live_normalizer E (ordered_integers comparisons (numeric plan))
    (rounding_float_plan (floating plan) (literals plan) rnd)).

Theorem joint_api : forall comparisons rnd plan,
  normalization_api (joint_normalize comparisons rnd plan).
Proof.
  intros. apply normalize_with_depth; [apply ordered_integers_ok|apply rounding_float_api].
Qed.

Definition joint_end comparisons rnd plan c := configured_end (joint_normalize comparisons rnd) plan c.

Theorem joint_execution : forall c im, check_caller c im (before c) = true ->
  forall comparisons rnd plan, (exists! o, joint_end comparisons rnd plan c o) /\
    forall o, joint_end comparisons rnd plan c o -> public_exit c o /\ o <> Undefined /\ o <> Terminated.
Proof.
  intros * Check cmp rnd plan. exact (configured_execution _ _ _ (joint_api cmp rnd) Check plan).
Qed.

Theorem joint_publication : forall c im cmp rnd plan t r p,
  check_caller c im (before c) = true -> joint_end cmp rnd plan c (Returned t r) ->
  verdict_of r = Publishes p ->
  publication c t r p /\ check_caller c im t = true /\
  forall other rounds s u v q, joint_end other rounds s c (Returned u v) ->
    verdict_of v = Publishes q -> r = v /\ p = q.
Proof.
  intros * Check Run Pub.
  destruct (configured_acceptance _ _ _ _ _ _ _ (joint_api cmp rnd) Check Run Pub)
    as [Accepted [Again Agree]].
  split; [exact Accepted|]. split; [exact Again|].
  intros * Done Verdict. exact (Agree _ s u v q (joint_api other rounds) Done Verdict).
Qed.

Theorem joint_original_agreement : forall c im cmp rnd plan t r p u v q,
  check_caller c im (before c) = true -> joint_end cmp rnd plan c (Returned t r) ->
  verdict_of r = Publishes p -> checked_run c (Returned u v) ->
  verdict_of v = Publishes q -> r = v /\ p = q.
Proof.
  intros * Check Run Pub Original Other.
  pose proof (proj1 (proj2 (joint_execution _ _ Check cmp rnd plan) _ Run)) as Safe.
  pose proof (proj1 (run_safe _ _ (caller_supplied _ _ Check) Original)) as Exit.
  destruct (exact_publication _ _ _ _ Safe Pub) as [R [P _]].
  destruct (exact_publication _ _ _ _ Exit Other) as [V [Q _]]. now rewrite R, P, V, Q.
Qed.
