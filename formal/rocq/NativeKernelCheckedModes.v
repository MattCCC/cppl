From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelDynamicSchedule.
From CppL Require Import NativeKernelDynamicParts.
From CppL Require Import NativeKernelNanLocals NativeKernelScaleSites NativeKernelRowOwners.
From CppL Require Import NativeKernelNanSites.
From CppL Require Import NativeKernelNanTests.
From CppL Require Import NativeKernelNanPlans NativeKernelNestedRowResults.
From CppL Require Import NativeKernelNanCases.
From CppL Require Import NativeKernelPredicatePartition NativeKernelScalePartition NativeKernelPredicateSelection NativeKernelCheckPartition.
From CppL Require Import NativeKernelCheckPlans NativeKernelCheckExits NativeKernelClassifiedSites NativeKernelPredicateRuns NativeKernelPredicateSites NativeKernelPredicateDispatch NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPropositions NativeKernelNanPartition.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Inductive checked_mode :=
| TableMode (mode : option site_mode)
| ParameterMode (F : fmt).

Definition checked_plan E f env i es mode m :=
  match mode with
  | TableMode kind => call_plan E f env i es kind m
  | ParameterMode F =>
     m = row_source E f env i es \/ exists route, m = row_selected E f env i es F route
  end.

Definition checked_coverage E f env i es mode :=
  checked_plan E f env i es mode (row_source E f env i es) /\
  match mode with
  | TableMode kind => covers_plans E f env i es kind
  | ParameterMode F => forall route,
     checked_plan E f env i es mode (row_selected E f env i es F route)
  end.

Theorem coverage_complete : forall E f env i es mode, checked_coverage E f env i es mode.
Proof.
  intros *;destruct mode as [kind|F].
  - split;[constructor|apply covers_every_plan].
  - split;[now left|]. intros route. right. now exists route.
Qed.

Definition copied_input id f i es env M :=
  In (i,es) (copied_pred id f) /\ exists c b, es = branch_args (stripped_branch c b) /\
    predicate_frame env M (stripped_branch c b).

Definition checked_input id f i es env M mode :=
  match mode with
  | TableMode None => typed_call id f i es env M \/ copied_input id f i es env M
  | TableMode (Some _) => classified_ready id f (i,es) env M
  | ParameterMode F => In (i,es) (nan_sites id f) /\ nan_bindings env M es F
  end.

Definition checked_ready id f i es env M :=
  post_ready id f i es env M \/ copied_input id f i es env M \/
  exists F, In (i,es) (nan_sites id f) /\ nan_bindings env M es F.

Lemma checked_membership : forall id f i es env M, checked_ready id f i es env M ->
  In (i,es) (nan_checked id f).
Proof.
  intros * [Earlier|[Copy|[F [Site _]]]];unfold nan_checked;rewrite !in_app_iff.
  - left. exact (post_membership _ _ _ _ _ _ Earlier).
  - right;left;exact (proj1 Copy).
  - right;now right.
Qed.

Lemma checked_ready_iff : forall id f i es env M,
  checked_ready id f i es env M <-> exists mode, checked_input id f i es env M mode.
Proof.
  intros. split.
  - intros [[Row|Typed]|[Copy|[F Nan]]].
    + exists (TableMode (Some IntegerMode)). exact Row.
    + exists (TableMode None). now left.
    + exists (TableMode None). now right.
    + exists (ParameterMode F). exact Nan.
  - intros [[[kind|]|F] Input];cbn [checked_input] in Input.
    + left. now left.
    + destruct Input;[left;now right|right;now left].
    + right;right;now exists F.
Qed.
