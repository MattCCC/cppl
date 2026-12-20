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
  NativeKernelPrimitive NativeKernelNumericResults NativeKernelPrimitiveTypes NativeKernelSignOrders NativeKernelFloatAllOrders.
Import ListNotations.
Local Open Scope nat_scope.

Definition comparison_normalize selections (plan : schedule) :=
  normalize_call (fun E => live_normalizer E (ordered_integers selections (numeric plan))
    (float_orders (floating plan) (literals plan))).

Theorem comparison_api : forall picks plan,
  normalization_api (comparison_normalize picks plan).
Proof.
  intros. apply normalize_with_depth; [apply ordered_integers_ok|apply scheduled_floats].
Qed.

Definition comparison_end picks plan c := configured_end (comparison_normalize picks) plan c.

Theorem comparison_execution : forall c im, check_caller c im (before c) = true ->
  forall picks plan, (exists! o, comparison_end picks plan c o) /\
    forall o, comparison_end picks plan c o -> public_exit c o /\ o <> Undefined /\ o <> Terminated.
Proof.
  intros * Check picks plan. exact (configured_execution _ _ _ (comparison_api picks) Check plan).
Qed.

Theorem comparison_publication : forall c im picks plan t r p,
  check_caller c im (before c) = true -> comparison_end picks plan c (Returned t r) ->
  verdict_of r = Publishes p ->
  publication c t r p /\ check_caller c im t = true /\
  forall other u v q, normal_end other c (Returned u v) ->
    verdict_of v = Publishes q -> r = v /\ p = q.
Proof.
  intros * Check Run Pub.
  destruct (configured_acceptance _ _ _ _ _ _ _ (comparison_api picks) Check Run Pub)
    as [Accepted [Again Agree]].
  split; [exact Accepted|]. split; [exact Again|].
  intros * Done Verdict.
  assert (Base : configured_end regular_plan other c (Returned u v)).
  { unfold configured_end. rewrite configured_original. exact Done. }
  exact (Agree regular_plan other u v q
    (fun s => mixed_api (floating s) (literals s) (numeric s)) Base Verdict).
Qed.
