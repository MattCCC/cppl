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
From CppL Require Import NativeKernelAboveLimit NativeKernelAboveOrders.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition limit_sites id f := floor_sites id f ++ outside_calls id f.
Definition limits_body id f := rne_body id f ++ limit_sites id f.

Lemma limit_split : forall id f, Permutation (after_rounding id f)
  (limit_sites id f ++ after_outside id f).
Proof.
  intros *; unfold limit_sites. rewrite <- app_assoc.
  transitivity (floor_sites id f ++ after_floor id f).
  - exact (split_floor id f).
  - apply Permutation_app_head. exact (split_outside id f).
Qed.

Lemma limits_split : forall id f, Permutation (body_sites f)
  (limits_body id f ++ class_body id f ++ after_outside id f).
Proof.
  intros id f. transitivity (rne_body id f ++ class_body id f ++ after_rounding id f).
  - exact (rne_split id f).
  - unfold limits_body. rewrite <- app_assoc. apply Permutation_app_head.
    transitivity (class_body id f ++ limit_sites id f ++ after_outside id f).
    + apply Permutation_app_head. exact (limit_split id f).
    + apply Permutation_app_swap_app.
Qed.

Theorem limits_partition : Permutation direct_calls
    (by_function (fun id f => limits_body id f ++ class_body id f) ++ by_function after_outside).
Proof. apply partition_by_function. intros id f. rewrite <- app_assoc. exact (limits_split id f). Qed.

Theorem limits_totals :
  (length direct_calls,length (by_function limits_body),length (by_function class_body),
    length (by_function after_outside)) = (956,849,94,13).
Proof. vm_compute. reflexivity. Qed.

Definition limits_ready id f p env st :=
  rne_ready id f p env st \/
  (In p (floor_sites id f) /\ exists w s t u, conversion_types env (memory st) w s t u) \/
  (In p (outside_calls id f) /\ exists w s v, above_inputs env (memory st) w s v).

Lemma limits_member : forall id f p env st, limits_ready id f p env st -> In p (limits_body id f).
Proof.
  intros * [R|[[R _]|[R _]]];apply in_or_app.
  - left;exact (rne_member _ _ _ _ _ R).
  - right;apply in_or_app;now left.
  - right;apply in_or_app;now right.
Qed.

Theorem limits_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M j t v, below j M -> limits_ready id f (i,es) env (State M j) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M j) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M j) else State M j) (Returned t v).
Proof.
  intros * Owner E env M j t v B [X|[[Site (w & s & d & b & Types)]|[Site (w & s & r & Inputs)]]] Src.
  - exact (rne_sites_return id f i es Owner E env M j t v B X Src).
  - assert (Actual : ends (recursive_source E (scope_of f) env i es) (State M j) (Returned t v)).
    { destruct (floor_shape id f i es Owner Site) as [-> [-> | ->]]; destruct Types as [From Target].
      - destruct (floor_exact E (scope_of f) env M j "target" "from" d b w s d b B
          ltac:(discriminate) ltac:(discriminate) Target From Target) as [h [_ All]].
        rewrite (same_end _ _ _ _ _ Src (All _ (raw_floor E (scope_of f) env "target" "from"))).
        apply All, original_floor.
      - destruct (floor_exact E (scope_of f) env M j "from" "target" w s d b d b B
          ltac:(discriminate) ltac:(discriminate) From Target Target) as [h [_ All]].
        rewrite (same_end _ _ _ _ _ Src (All _ (raw_floor E (scope_of f) env "from" "target"))).
        apply All, original_floor. }
    pose proof (floor_site_returns id f i es Owner Site E env M j w s d b (Returned t v) B Types Actual)
      as Floor.
    destruct (floor_shape id f i es Owner Site) as [-> [-> | ->]];exact Floor.
  - destruct (outside_args_exact id f i es Owner Site) as [-> ->].
    destruct (above_orders E (scope_of f) env M j w s r B Inputs) as [p [_ All]].
    destruct (All (Returned t v)) as [Direct Orders].
    destruct (NativeCxxOrderBridge.operands_arranged rv E (fact_args E (scope_of f) env above_args)
      (kernel E finish_id) (State M j) eq_refl) as (order & run & Plan & Eq).
    apply (above_replay E (scope_of f) env M j w s r B Inputs (Returned t v)).
    apply (proj2 Direct), (proj1 (Orders order run Plan)). destruct Src as [m Src].
    exists m. intros d Large. rewrite <- Eq. apply Src. exact Large.
Qed.
