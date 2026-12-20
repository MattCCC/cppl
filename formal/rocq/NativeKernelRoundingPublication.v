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
  NativeKernelPrimitive NativeKernelNumericResults NativeKernelPrimitiveTypes NativeKernelRoundedAll.
Import ListNotations.
Local Open Scope nat_scope.

Definition rounding_float_plan (out ins rnd : nat -> selection) j :=
  rounded_dispatch (out j) (ins j) (rnd j).

Definition round_normalize (rnd : nat -> selection) (plan : schedule) :=
  normalize_call (fun E => live_normalizer E (mixed_integer (numeric plan))
    (rounding_float_plan (floating plan) (literals plan) rnd)).

Theorem rounding_float_api : forall out ins rnd j,
  float_dispatch_ok (rounding_float_plan out ins rnd j).
Proof.
  intros out ins rnd j E a b o T ts. revert E a b.
  exact (rounded_contract (out j) (ins j) (rnd j) o T ts).
Qed.

Theorem round_normalize_api : forall rnd plan,
  normalization_api (round_normalize rnd plan).
Proof.
  intros rnd plan. apply normalize_with_depth.
  - intros j. destruct (numeric plan) as [[[cmp div] fit]|].
    + apply numeric_orders_ok.
    + exact normalize_primitive_refines_proof.
  - apply rounding_float_api.
Qed.

Definition rounding_end rnd plan c := configured_end (round_normalize rnd) plan c.

Theorem rounding_execution : forall c im, check_caller c im (before c) = true ->
  forall rnd plan, (exists! o, rounding_end rnd plan c o) /\
    forall o, rounding_end rnd plan c o -> public_exit c o /\ o <> Undefined /\ o <> Terminated.
Proof.
  intros * Check rnd plan. exact (configured_execution _ _ _ (round_normalize_api rnd) Check plan).
Qed.

Theorem rounding_publication : forall c im rnd plan t r p,
  check_caller c im (before c) = true -> rounding_end rnd plan c (Returned t r) ->
  verdict_of r = Publishes p ->
  publication c t r p /\ check_caller c im t = true /\
  forall u v q, (checked_run c (Returned u v) \/
    (exists other, normal_end other c (Returned u v)) \/
    (exists picks other, rounding_end picks other c (Returned u v))) ->
    verdict_of v = Publishes q -> r = v /\ p = q.
Proof.
  intros * Check Run Published.
  destruct (configured_acceptance _ _ _ _ _ _ _ (round_normalize_api rnd) Check Run Published)
    as [Accepted [Again Agree]].
  split; [exact Accepted|]. split; [exact Again|].
  intros u v q Other Verdict. destruct Other as [Known | [[other Done]|[picks [other Done]]]].
  - pose proof (proj1 (run_safe _ _ (caller_supplied _ _ Check) Known)) as Exit.
    pose proof (proj1 (proj2 (rounding_execution _ _ Check rnd plan) _ Run)) as Safe.
    destruct (exact_publication _ _ _ _ Safe Published) as [R [P _]].
    destruct (exact_publication _ _ _ _ Exit Verdict) as [V [Q _]]. now rewrite R, P, V, Q.
  - assert (Base : configured_end regular_plan other c (Returned u v)).
  { unfold configured_end. rewrite configured_original. exact Done. }
  exact (Agree regular_plan other u v q
    (fun s => mixed_api (floating s) (literals s) (numeric s)) Base Verdict).
  - exact (Agree _ other u v q (round_normalize_api picks) Done Verdict).
Qed.
