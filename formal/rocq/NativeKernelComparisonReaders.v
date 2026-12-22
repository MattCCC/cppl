From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
From CppL Require Import NativeKernelIndexedRead.
From CppL Require Import NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeTypeAdmission NativeKernelOutsideCall NativeKernelLimitsPartition NativeKernelBracedInteger NativeKernelIntegerFactoryNames NativeKernelIntegerFactoryLiterals NativeKernelBoxedField NativeKernelPremiseHeap NativeKernelTypes NativeKernelValues NativeKernelTrees NativeKernelFactSteps NativeKernelFactorySupply NativeKernelFactoryLeaves NativeKernelFactoryTypeCalls NativeKernelRecursiveExits.
From CppL Require Import NativeKernelPredicateSites.
From CppL Require Import NativeKernelPredicateNames.
From CppL Require Import NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelPredicateFields NativeKernelPairSlot.
From CppL Require Import NativeKernelComparisonInputs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma named_observes : forall E sc env M e r, named_argument E sc env M e r ->
  forall j, reads_here (State M j) (act (fact_arg E sc env e)).
Proof. intros * [_ Get] j d t v H. rewrite Get in H. now injection H. Qed.

Theorem direct_readers : forall E f env M j p op w s x y,
  predicate_scope (scope_of f) -> primitive_pair env M p op w s x y ->
  call_replayed E f env pred_direct (State M j).
Proof.
  intros * Scope Pair.
  pose proof (proj2 (primitive_fields env M p op w s x y Pair)) as Vec.
  pose proof (proj2 (primitive_names_read E (scope_of f) env M p op w s x y Pair)) as Name.
  destruct (pair_place E _ env M _ _ _ _ _ Name Vec false) as [a [_ [_ Left]]].
  destruct (pair_place E _ env M _ _ _ _ _ Name Vec true) as [b [_ [_ Right]]].
  assert (Reads : forall st, memory st = M ->
    Forall (fun e => reads_here st (act (fact_arg E (scope_of f) env e))) pred_direct).
  { intros [N m] Heap. cbn [memory] in Heap. subst N.
    constructor;[|constructor;[|constructor;[|constructor]]].
    - exact (named_observes _ _ _ _ _ _ (primitive_type_read E (scope_of f) env M p op w s x y Scope Pair) m).
    - exact (named_observes _ _ _ _ _ _ Left m).
    - exact (named_observes _ _ _ _ _ _ Right m). }
  apply replay_readers. apply Reads.
  exact (replay_memory (entry_roles E (kernel E) f env pred_direct) (State M j)).
Qed.
