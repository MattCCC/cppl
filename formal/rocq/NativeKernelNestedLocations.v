From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
From CppL Require Import NativeCxxInteger NativeCxxDepth NativeCxxProgramDepth NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxEquations NativeCxxArgumentOrder NativeCxxReadOrder NativeCxxSimpleCalls NativeCxxSingleAction
  NativeCxxSparseOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelProgram NativeKernelEntryOrder
  NativeKernelCallSites NativeKernelSparseCalls NativeKernelFieldOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelScheduleTransport.
From CppL Require Import NativeKernelScheduleTree.
From CppL Require Import NativeKernelScheduleGate.
From CppL Require Import NativeKernelDirectDepths NativeKernelFiniteReplay NativeKernelDirectCutoff.
From CppL Require Import NativeKernelScheduleDepth NativeKernelReturningSites NativeKernelFloatFactoryResults NativeKernelDirectReplay NativeKernelMotivePrediction.
From CppL Require Import NativeKernelExactSlots NativeKernelExactGate NativeKernelExactTree.
From CppL Require Import NativeKernelTrialTransport NativeKernelAnyTreeExit NativeKernelScheduleProbe NativeKernelComparisonExits NativeKernelPredictedDepth NativeKernelScheduledReplay.
From CppL Require Import
  NativeKernelOperandChoice NativeKernelAdaptiveOrder NativeKernelScriptedOrder NativeKernelOrderBallots
  NativeKernelOrderCompiler NativeKernelOrderUniform NativeKernelOrderStability NativeKernelOrderTrace
  NativeKernelTraceReplay NativeKernelOrderDepthTest NativeKernelOrderProfiles NativeKernelOrderPartition
  NativeKernelOrderPrefix NativeKernelOrderResults NativeKernelOrderExecution NativeKernelOrderProbe
  NativeKernelProbeDepth NativeKernelOrderSlots NativeKernelOrderCoupling NativeKernelSlotProfiles
  NativeKernelDepth NativeKernelVariableOrder NativeKernelAdaptiveDepths NativeKernelAdaptiveLogic
  NativeKernelAdaptiveReplay NativeKernelAdaptiveSites NativeKernelOrderInterrupt NativeKernelArgumentCutoff
  NativeKernelReplayInterrupt NativeKernelRecordedPeak NativeKernelTraceExtension NativeKernelScheduledPrediction
  NativeKernelOrderPeak NativeKernelOrderClassification NativeKernelDeliveryPartition NativeKernelAdaptivePrediction
  NativeKernelPredictionAgreement NativeKernelRecordedOrigin.
From CppL Require Import NativeKernelNestedPolicy NativeKernelTraceTransport NativeKernelPredictionSites.
From CppL Require Import NativeKernelNestedTraces.
From CppL Require Import NativeKernelNestedAdaptiveReplay NativeKernelNestedThresholds NativeKernelNestedPeak NativeKernelNestedDelivery NativeKernelDeliveryOrigin.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition family_locations E f env M n i es p :=
  forall test, tested_children E f env es test -> forall pick fuel outer,
  exists o, located outer (nested_args E f env es test pick fuel) (kernel E i) (State M n) o /\
    delivery E M n p o.

Theorem family_locations_iff : forall E f env M n i es p,
  valid_environment E env -> forallb clean_expr es = true ->
  (family_delivery E f env M n i es p <-> family_locations E f env M n i es p).
Proof.
  intros * Good Clean.
  split;intros All test Check pick fuel outer.
  - exact (proj1 (delivery_origin_iff E M n p outer _ (kernel E i)
      (valid_steady E _ (tested_depths E f env es test pick fuel Good Clean Check))
      (kernel_valid E i)) (All test Check pick fuel outer)).
  - exact (proj2 (delivery_origin_iff E M n p outer _ (kernel E i)
      (valid_steady E _ (tested_depths E f env es test pick fuel Good Clean Check))
      (kernel_valid E i)) (All test Check pick fuel outer)).
Qed.

Theorem predicted_locations : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p, delivers E M n p (row_source E f env i es) /\
    family_locations E f env M n i es p.
Proof.
  intros * Owner Member Fresh Inputs Good.
  destruct (family_adaptive _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  exists p. split;[assumption|].
  exact (proj1 (family_locations_iff E f env M n i es p Good
    (body_site_clean id f i es Owner Member)) All).
Qed.

Theorem granted_locations : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  always_allocates E ->
  exists p, forall test, tested_children E f env es test ->
    forall pick fuel outer, exists v, memory v = M /\ n <= next v /\
      located outer (nested_args E f env es test pick fuel) (kernel E i) (State M n) (response p v).
Proof.
  intros * Owner Member Fresh Inputs Good Grant.
  destruct (family_adaptive _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & _ & All).
  exists p. intros test Check pick fuel outer.
  exact (delivery_granted_location E M n p outer _ (kernel E i)
    (valid_steady E _ (tested_depths E f env es test pick fuel Good
      (body_site_clean id f i es Owner Member) Check)) (kernel_valid E i) Grant
    (All test Check pick fuel outer)).
Qed.

Theorem family_substitution : forall E f env M n i es,
  family_delivery E f env M n i es None ->
  forall test, tested_children E f env es test -> forall pick fuel outer d t r,
    nested_policy E f env i es test pick fuel outer d (State M n) <> Some (Returned t r).
Proof.
  intros * All test Check pick fuel outer d t r Hit.
  destruct (policies_value _ _ _ _ _ _ (All test Check pick fuel) outer d t r Hit)
    as [_ [_ Bad]]. discriminate.
Qed.

Theorem family_result : forall E f env M n i es r,
  family_delivery E f env M n i es (Some r) ->
  forall test, tested_children E f env es test -> forall pick fuel outer d t e,
    nested_policy E f env i es test pick fuel outer d (State M n) = Some (Raised t e) ->
    only_allocation e /\ served E e.
Proof.
  intros * All test Check pick fuel outer d t e Hit.
  destruct (policies_raise _ _ _ _ _ _ (All test Check pick fuel) outer d t e Hit)
    as [_ [_ [[_ Bad]|Ok]]];[discriminate|assumption].
Qed.

Theorem predicted_substitution : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  forall test, tested_children E f env es test -> forall pick fuel outer d t,
  nested_policy E f env i es test pick fuel outer d (State M n) = Some (Raised t SubstitutionFailure) ->
  delivers E M n None (row_source E f env i es) /\ family_delivery E f env M n i es None.
Proof.
  intros * Owner Member Fresh Inputs Good test Check pick fuel outer d t Hit.
  destruct (family_adaptive _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  destruct (proj1 (delivery_substitution _ _ _ _ _)
    (delivered_exit _ _ _ _ _ (All test Check pick fuel outer) _ _ Hit)) as [_ [_ ->]].
  now split.
Qed.

Theorem predicted_result : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  forall test, tested_children E f env es test -> forall pick fuel outer d t r,
  nested_policy E f env i es test pick fuel outer d (State M n) = Some (Returned t r) ->
  delivers E M n (Some r) (row_source E f env i es) /\ family_delivery E f env M n i es (Some r).
Proof.
  intros * Owner Member Fresh Inputs Good test Check pick fuel outer d t r Hit.
  destruct (family_adaptive _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  destruct (policies_value _ _ _ _ _ _ (All test Check pick fuel) outer d t r Hit)
    as [_ [_ ->]]. now split.
Qed.

Theorem no_return_after_rejection : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  forall test, tested_children E f env es test -> forall pick fuel outer d t,
  nested_policy E f env i es test pick fuel outer d (State M n) = Some (Raised t SubstitutionFailure) ->
  forall other, tested_children E f env es other -> forall choice budget policy h u x,
    nested_policy E f env i es other choice budget policy h (State M n) <> Some (Returned u x).
Proof.
  intros * Owner Member Fresh Inputs Good test Check pick fuel outer d t Hit.
  exact (family_substitution E f env M n i es
    (proj2 (predicted_substitution _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good test Check pick fuel outer d t Hit))).
Qed.

Theorem only_refusals_after_return : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  forall test, tested_children E f env es test -> forall pick fuel outer d t r,
  nested_policy E f env i es test pick fuel outer d (State M n) = Some (Returned t r) ->
  forall other, tested_children E f env es other -> forall choice budget policy h u e,
    nested_policy E f env i es other choice budget policy h (State M n) = Some (Raised u e) ->
    only_allocation e /\ served E e.
Proof.
  intros * Owner Member Fresh Inputs Good test Check pick fuel outer d t r Hit.
  exact (family_result E f env M n i es r
    (proj2 (predicted_result _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good test Check pick fuel outer d t r Hit))).
Qed.
