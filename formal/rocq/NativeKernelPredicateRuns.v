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
  exists order run, arranged rv (fact_args E sc env es) order run /\
    m = NativeCxxOrderBridge.begun_run (fact_args E sc env es) run (kernel E i).

(* The value a comparison returns states the proposition. *)
Lemma comparison_post : forall E sc env M j es T x y, pred_inputs E sc env M j es T x y ->
  forall (m : exec rv) n s,
  wp m (returns M n (eq (comparison_value T x y))) (returns M n only_allocation) s ->
  wp m (returns M n (states (PEq T x y))) (returns M n only_allocation) s.
Proof.
  intros * (a & b & c & _ & _ & _ & Fit & X & Y & _) m n s [o [End Post]].
  exists o. split;[exact End|].
  destruct o as [t r| | |];try assumption. destruct Post as [Heap [Le <-]].
  exact (conj Heap (conj Le (conj eq_refl (conj Fit (conj X Y))))).
Qed.

Lemma comparison_run : forall E sc env M j es T x y,
  below j M -> pred_inputs E sc env M j es T x y ->
  forall m, predicate_run E sc env comparison_id es m ->
    pure m M j (states (PEq T x y)) only_allocation.
Proof.
  intros * B Args m Route.
  pose proof (comparison_later E sc env M j es T x y B Args) as All. cbv zeta in All.
  destruct Route as [-> | (order & run & Plan & ->)].
  - exact (comparison_post E sc env M j es T x y Args _ j _ (proj1 (All j (le_n j)))).
  - apply NativeCxxOrderBridge.pure_begun. intros n Le.
    exact (comparison_post E sc env M j es T x y Args _ n _
      (proj2 (proj2 (All n Le) order (arrangement_permutation _ _ _ _ Plan)) run Plan)).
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
  split;[apply (predicate_runs E (scope_of f) env M j c b B Scope Frame);now left|].
  destruct (predicate_inputs E (scope_of f) env M j (stripped_branch c b) B Scope Frame)
    as (T & x & y & P & Args).
  rewrite <- predicate_branch_fact,P.
  intros order Perm. split;[now apply every_order|]. intros run Plan.
  exact (comparison_post E (scope_of f) env M j _ T x y Args _ j _
    (proj2 (proj2 (comparison_orders E (scope_of f) env M j _ T x y B Args) order Perm) run Plan)).
Qed.
