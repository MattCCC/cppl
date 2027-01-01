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
From CppL Require Import NativeKernelLiteralClock NativeKernelBoundReader NativeKernelComparisonReaders.
From CppL Require Import NativeKernelPolarityTiming.
From CppL Require Import NativeKernelPredicateSelection NativeKernelConditionUnwind.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition condition_body id f := limits_body id f ++ fixed_pred id f.
Definition condition_class id f := class_body id f ++ copied_pred id f.

Lemma condition_split : forall id f, Permutation (body_sites f)
  (condition_body id f ++ condition_class id f ++ after_predicate id f).
Proof.
  intros id f. transitivity (limits_body id f ++ class_body id f ++ after_outside id f).
  - exact (limits_split id f).
  - unfold condition_body,condition_class. rewrite <- !app_assoc. apply Permutation_app_head.
    transitivity (class_body id f ++ fixed_pred id f ++ copied_pred id f ++ after_predicate id f).
    + apply Permutation_app_head. rewrite app_assoc.
      transitivity (pred_sites id f ++ after_predicate id f).
      * exact (split_predicate id f).
      * apply Permutation_app_tail. exact (predicate_division id f).
    + apply Permutation_app_swap_app.
Qed.

Theorem condition_partition : Permutation direct_calls
    (by_function (fun id f => condition_body id f ++ condition_class id f) ++ by_function after_predicate).
Proof. apply partition_by_function. intros id f. rewrite <- app_assoc. exact (condition_split id f). Qed.

Theorem condition_totals :
  (length direct_calls,length (by_function condition_body),length (by_function condition_class),
    length (by_function after_predicate)) = (974,864,100,10).
Proof. vm_compute. reflexivity. Qed.

Definition condition_ready id f p env st :=
  limits_ready id f p env st \/ (In p (fixed_pred id f) /\ fixed_bindings env (memory st) p).

Lemma condition_member : forall id f p env st, condition_ready id f p env st -> In p (condition_body id f).
Proof.
  intros * [R|[R _]];apply in_or_app;[left;exact (limits_member _ _ _ _ _ R)|now right].
Qed.

Theorem condition_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M j t v, below j M -> condition_ready id f (i,es) env (State M j) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M j) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M j) else State M j) (Returned t v).
Proof.
  intros * Owner E env M j t v B [X|[Site Bind]] Src.
  - exact (limits_result id f i es Owner E env M j t v B X Src).
  - exact (fixed_pred_return id f i es Owner Site E env M j t v B Bind Src).
Qed.
