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
From CppL Require Import Semantics NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeKernelVectorCalls.
From CppL Require Import NativeKernelBoundReader NativeKernelVectorReaders.
From CppL Require Import NativeKernelRnePartition NativeKernelRoundingArguments NativeKernelModulusClock NativeKernelLinear NativeKernelLinearWrap NativeKernelConversionBounds NativeKernelConversionWitness NativeKernelValues NativeKernelTypes NativeKernelRecursiveExits.
From CppL Require Import NativeKernelConversionSites NativeKernelTwoEvaluations.
From CppL Require Import NativeKernelLimitClocks.
From CppL Require Import NativeKernelLimitReads NativeKernelSpanArithmetic NativeKernelCleanActions.
From CppL Require Import NativeKernelSpanOrders NativeKernelFloorTotal NativeKernelSubscriptOperands.
From CppL Require Import NativeKernelFloorPlans.
From CppL Require Import NativeKernelLinearState NativeKernelPremiseHeap NativeKernelFloorReplay.
From CppL Require Import NativeKernelOutsideCall.
From CppL Require Import NativeKernelAboveLimit.
From CppL Require Import NativeKernelPredicateSites NativeKernelPredicatePartition NativeKernelPredicateSelection NativeKernelLimitsPartition NativeKernelPredicateLiteral NativeKernelBoxedField NativeKernelConditionUnwind.
From CppL Require Import NativeKernelScaleSites.
From CppL Require Import NativeKernelScaleFields.
From CppL Require Import NativeKernelScaleDecision.
From CppL Require Import NativeKernelVaryingChoice.
From CppL Require Import NativeKernelScaleArguments NativeKernelScaleSyntax.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition scale_body id f := condition_body id f ++ scale_sites id f.

Lemma scale_split : forall id f, Permutation (body_sites f)
  (scale_body id f ++ condition_class id f ++ after_scale id f).
Proof.
  intros id f. transitivity (condition_body id f ++ condition_class id f ++ after_predicate id f).
  - exact (condition_split id f).
  - unfold scale_body. rewrite <- app_assoc. apply Permutation_app_head.
    transitivity (condition_class id f ++ scale_sites id f ++ after_scale id f).
    + apply Permutation_app_head. exact (split_scale id f).
    + apply Permutation_app_swap_app.
Qed.

Theorem scale_partition : Permutation direct_calls
    (by_function (fun id f => scale_body id f ++ condition_class id f) ++ by_function after_scale).
Proof. apply partition_by_function. intros id f. rewrite <- app_assoc. exact (scale_split id f). Qed.

Theorem scale_totals :
  (length direct_calls,length (by_function scale_body),length (by_function condition_class),
    length (by_function after_scale)) = (971,862,100,9).
Proof. vm_compute. reflexivity. Qed.

Definition scale_ready id f p env st :=
  condition_ready id f p env st \/ (In p (scale_sites id f) /\ exists v factor, scale_bindings env (memory st) v factor).

Lemma scale_member : forall id f p env st, scale_ready id f p env st -> In p (scale_body id f).
Proof.
  intros * [R|[R _]];apply in_or_app;[left;exact (condition_member _ _ _ _ _ R)|now right].
Qed.

Theorem scale_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M j t v, below j M -> scale_ready id f (i,es) env (State M j) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M j) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M j) else State M j) (Returned t v).
Proof.
  intros * Owner E env M j t v B [X|[Site Bind]] Src.
  - exact (condition_result id f i es Owner E env M j t v B X Src).
  - destruct (scale_shape id f i es Owner Site) as [-> ->].
    destruct Bind as [ptr [factor Bind]].
    destruct (scaled_execution E (scope_of f) env M j _ _ Bind (Returned t v)) as [S All].
    intros us order Perm. split;[now apply every_order|].
    intros run Plan. apply (proj2 (All order run Plan)).
    destruct (NativeCxxOrderBridge.operands_arranged rv E (fact_args E (scope_of f) env scale_args)
      (kernel E scaled_id) (State M j) eq_refl) as (order' & run' & Plan' & Eq).
    apply (proj1 (All order' run' Plan')). destruct Src as [m Src]. exists m. intros d Large.
    rewrite <- Eq. apply Src. exact Large.
Qed.
