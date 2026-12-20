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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition nan_class id f := condition_class id f ++ nan_sites id f.
Definition nan_checked id f := fully_classified id f ++ copied_pred id f ++ nan_sites id f.

Lemma nan_split : forall id f, Permutation (body_sites f)
  (scale_body id f ++ nan_class id f ++ after_nan id f).
Proof.
  intros id f. transitivity (scale_body id f ++ condition_class id f ++ after_scale id f).
  - exact (scale_split id f).
  - unfold nan_class. rewrite <- app_assoc. apply Permutation_app_head.
    apply Permutation_app_head. exact (nan_split_sites id f).
Qed.

Theorem nan_partition : Permutation direct_calls
    (by_function (fun id f => scale_body id f ++ nan_class id f) ++ by_function after_nan).
Proof. apply partition_by_function. intros id f. rewrite <- app_assoc. exact (nan_split id f). Qed.

Theorem nan_totals :
  (length direct_calls,length (by_function scale_body),length (by_function nan_class),
    length (by_function after_nan),length (by_function nan_checked)) = (950,841,98,11,106).
Proof. vm_compute. reflexivity. Qed.

Lemma nan_class_checked : forall id f p, In p (nan_class id f) -> In p (nan_checked id f).
Proof.
  intros id f p. unfold nan_class,nan_checked,condition_class,fully_classified,
    NativeKernelStaticMovePartition.class_body,NativeKernelPairPartition.ordered_groups,
    NativeKernelCheckPartition.typed_sites,NativeKernelPairPartition.substitution_sites.
  rewrite !in_app_iff. tauto.
Qed.
