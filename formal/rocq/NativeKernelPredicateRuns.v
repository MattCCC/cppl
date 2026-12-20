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
From CppL Require Import NativeKernelConditionLiteral NativeKernelPrimitiveVector.
From CppL Require Import NativeKernelNegativeEquality NativeKernelCondition.
From CppL Require Import NativeKernelPredicateDispatch NativeKernelSubscriptOperands.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition predicate_run E sc env i es m :=
  m = recursive_source E sc env i es \/
  exists order run, arranged rv (fact_args E sc env es) order run /\ m = run (kernel E i).

Lemma comparison_run : forall E sc env M j es T x y,
  below j M -> pred_inputs E sc env M j es T x y ->
  forall m, predicate_run E sc env comparison_id es m ->
    pure m M j (states (PEq T x y)) only_allocation.
Proof.
  intros * B Args m Route.
  destruct (comparison_orders E sc env M j es T x y B Args) as [Source Orders].
  assert (Post : pure m M j (eq (comparison_value T x y)) only_allocation).
  { destruct Route as [-> | (order & run & Plan & ->)];[exact Source|].
    exact (proj2 (Orders order (arrangement_permutation _ _ _ _ Plan)) run Plan). }
  destruct Args as (a & b & c & _ & _ & _ & Fit & X & Y & _).
  destruct Post as [o [End Post]]. exists o. split;[exact End|].
  destruct o as [t r| | |];try assumption. destruct Post as [Heap [Le <-]].
  exact (conj Heap (conj Le (conj eq_refl (conj Fit (conj X Y))))).
Qed.

Theorem predicate_runs : forall E sc env M j c b, below j M -> predicate_scope sc ->
  let branch := stripped_branch c b in
  predicate_frame env M branch ->
  forall m, predicate_run E sc env comparison_id (branch_args branch) m ->
    pure m M j (states (pred c b)) only_allocation.
Proof.
  intros * B Scope branch Frame m Route.
  destruct (predicate_inputs E sc env M j branch B Scope Frame) as (T & x & y & P & Args).
  rewrite <- predicate_branch_fact. fold branch. rewrite P.
  exact (comparison_run E sc env M j _ T x y B Args m Route).
Qed.

Theorem predicate_call_orders : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (pred_sites id f) ->
  forall E env M j c b, below j M ->
  es = branch_args (stripped_branch c b) -> predicate_frame env M (stripped_branch c b) ->
  pure (recursive_source E (scope_of f) env i es) M j (states (pred c b)) only_allocation /\
  all_orders (entry_roles E (kernel E) f env es) (kernel E i)
    (returns M j (states (pred c b))) (returns M j only_allocation) (State M j).
Proof.
  intros * Owner Site E env M j c b B Args Frame.
  pose proof (predicate_names id f _ Owner Site) as Scope.
  destruct (predicate_form id f i es Owner Site) as [-> _]. subst es.
  pose proof (predicate_runs E (scope_of f) env M j c b B Scope Frame) as Run.
  split;[apply Run;now left|]. intros order Perm. split;[now apply every_order|].
  intros run Plan. apply Run. right. exists order,run. now split.
Qed.
