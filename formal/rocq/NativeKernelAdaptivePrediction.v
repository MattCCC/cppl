From Stdlib Require Import String List Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxDepth NativeCxxProgramDepth NativeCxxOperandSelection NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxEquations NativeKernelProgram NativeKernelDepth
  NativeKernelEntryOrder NativeKernelCallSites NativeKernelVariableOrder NativeKernelFloatFactoryResults.
From CppL Require Import NativeKernelDirectDepths NativeKernelDirectReplay NativeKernelMotivePrediction.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
From CppL Require Import NativeKernelOrderUniform NativeKernelOrderStability.
From CppL Require Import NativeCxxArgumentOrder NativeKernelFiniteReplay.
From CppL Require Import NativeKernelAdaptiveDepths NativeKernelAdaptiveLogic.
From CppL Require Import NativeKernelAdaptiveReplay NativeKernelDirectCutoff.
From CppL Require Import NativeKernelOrderDepthTest NativeKernelOrderTrace NativeKernelTraceReplay.
From CppL Require Import NativeKernelAdaptiveSites NativeKernelOrderPeak.
From CppL Require Import NativeKernelOrderProfiles NativeKernelRecordedPeak.
From CppL Require Import NativeKernelOrderClassification NativeKernelPredictedCalls NativeKernelComparisonExits NativeKernelOuterPrediction NativeKernelLogic NativeKernelPredictedDepth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Definition ordered_delivery E M n p us (k : list rv -> exec rv) :=
  by_arrangement rv us k (NativeCxxOrderBridge.started us (State M n)) (classified (delivery E M n p)).
Definition adaptive_delivery E M n p us (k : list rv -> exec rv) :=
  forall pick, delivers E M n p (policy_call pick us k).

Theorem policy_delivery : forall E M n p us k, steady_arguments us ->
  (ordered_delivery E M n p us k <-> adaptive_delivery E M n p us k).
Proof.
  intros * Steady. exact (policy_classification us k (NativeCxxOrderBridge.started us (State M n))
    (delivery E M n p) Steady).
Qed.

Theorem delivery_ballots : forall E M n p us k, steady_arguments us ->
  (adaptive_delivery E M n p us k <->
   forall plan, In plan (ballots (length us)) ->
     delivers E M n p (NativeCxxOrderBridge.begun_run us (compile_plan rv plan us) k)).
Proof.
  intros * Steady. rewrite <- (policy_delivery _ _ _ _ _ _ Steady).
  exact (profile_ballots rv us k (NativeCxxOrderBridge.started us (State M n)) _
    (classified_ext (delivery E M n p))).
Qed.

Theorem delivery_bound : forall E M n p us k, steady_arguments us ->
  ordered_delivery E M n p us k ->
  exists b, forall pick, exists o, delivery E M n p o /\
    forall j, b <= j -> policy_call pick us k j (State M n) = Some o.
Proof.
  intros * Steady All. exact (classified_together _ _ _ _ Steady All).
Qed.

Theorem delivery_peak : forall E M n p us k, valid_arguments E us ->
  (forall args, depths_valid E (k args)) ->
  ordered_delivery E M n p us k ->
  exists plan b o, valid_positions (length us) plan /\
    cutoff (policy_call (scripted plan) us k) (State M n) b o /\ delivery E M n p o /\
    forall j, all_at rv us k (NativeCxxOrderBridge.started us (State M n)) j <-> b <= j.
Proof.
  intros * Good Body All. exact (classified_peak E _ _ _ _ Good Body All).
Qed.

Theorem prediction_orders : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p, delivers E M n p (row_source E f env i es) /\
    ordered_delivery E M n p (entry_roles E (kernel E) f env es) (kernel E i).
Proof.
  intros * Owner Member Fresh Inputs Good.
  destruct (orders_deliver _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as [p All].
  exists p. split.
  - apply All. now left.
  - intros order run Arr.
    exact (All (NativeCxxOrderBridge.begun_run (entry_roles E (kernel E) f env es) run (kernel E i))
      (or_intror (ex_intro _ order (ex_intro _ run (conj Arr eq_refl))))).
Qed.

Theorem prediction_adaptive : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p, delivers E M n p (row_source E f env i es) /\
    forall pick, delivers E M n p (adaptive_call E f env i es pick).
Proof.
  intros * Owner Member Fresh Inputs Good.
  pose proof (body_site_clean id f i es Owner Member) as Clean.
  pose proof (arguments_valid E (scope_of f) env es Good Clean) as Valid.
  destruct (prediction_orders _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  exists p. split;[assumption|].
  exact (proj1 (policy_delivery _ _ _ _ _ _ (valid_steady E _ Valid)) All).
Qed.

Theorem prediction_bound : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p b, delivers E M n p (row_source E f env i es) /\
    forall pick, exists o, delivery E M n p o /\
      forall j, b <= j -> adaptive_call E f env i es pick j (State M n) = Some o.
Proof.
  intros * Owner Member Fresh Inputs Good.
  pose proof (body_site_clean id f i es Owner Member) as Clean.
  pose proof (arguments_valid E (scope_of f) env es Good Clean) as Valid.
  destruct (prediction_orders _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  destruct (delivery_bound _ _ _ _ _ _ (valid_steady E _ Valid) All) as [b Bound].
  exists p,b. now split.
Qed.

Theorem prediction_peak : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p plan b o, valid_positions (length (entry_roles E (kernel E) f env es)) plan /\
    delivers E M n p (row_source E f env i es) /\
    cutoff (adaptive_call E f env i es (scripted plan)) (State M n) b o /\
    delivery E M n p o /\ forall j, call_ready E f env i es (State M n) j <-> b <= j.
Proof.
  intros * Owner Member Fresh Inputs Good.
  pose proof (body_site_clean id f i es Owner Member) as Clean.
  pose proof (arguments_valid E (scope_of f) env es Good Clean) as Valid.
  destruct (prediction_orders _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  destruct (delivery_peak _ _ _ _ _ _ Valid (kernel_valid E i) All)
    as (plan & b & o & ValidPlan & Cut & Exit & Peak).
  exists p,plan,b,o. split;[assumption|]. split;[assumption|].
  split;[assumption|now split].
Qed.
