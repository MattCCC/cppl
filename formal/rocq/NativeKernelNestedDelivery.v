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
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition family_delivery E f env M n i es p :=
  forall test, tested_children E f env es test -> forall pick fuel,
  adaptive_delivery E M n p (nested_args E f env es test pick fuel) (kernel E i).

Theorem family_adaptive : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p, delivers E M n p (row_source E f env i es) /\
    family_delivery E f env M n i es p.
Proof.
  intros * Owner Member Fresh Inputs Good.
  destruct (prediction_adaptive _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & Source & All).
  exists p. split;[assumption|]. intros test Check pick fuel outer.
  destruct (tree_profile _ _ _ _ _ _ (trace_prediction _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good)
    test Check pick fuel outer) as (plan & _ & Eq).
  exact (transfer_delivery _ _ _ _ _ _ (fun j => eq_sym (Eq j)) (All (scripted plan))).
Qed.

Theorem family_uniform : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p b, delivers E M n p (row_source E f env i es) /\
    forall test, tested_children E f env es test -> forall pick fuel outer,
      exists o, delivery E M n p o /\
        forall j, b <= j -> nested_policy E f env i es test pick fuel outer j (State M n) = Some o.
Proof.
  intros * Owner Member Fresh Inputs Good.
  destruct (prediction_bound _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & b & Source & Uniform).
  exists p,b. split;[assumption|]. intros test Check pick fuel outer.
  destruct (tree_profile _ _ _ _ _ _ (trace_prediction _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good)
    test Check pick fuel outer) as (plan & _ & Eq).
  destruct (Uniform (scripted plan)) as (o & Exit & Done).
  exists o. split;[assumption|]. intros. now rewrite Eq,Done.
Qed.

Theorem family_granted : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  always_allocates E ->
  exists p b, (exists t, memory t = M /\ n <= next t /\
    forall d, b <= d -> row_source E f env i es d (State M n) = Some (response p t)) /\
    forall test, tested_children E f env es test -> forall pick fuel outer,
      exists t, memory t = M /\ n <= next t /\
        forall d, b <= d -> nested_policy E f env i es test pick fuel outer d (State M n) =
          Some (response p t).
Proof.
  intros * Owner Member Fresh Inputs Good Grant.
  destruct (granted_prediction _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good Grant) as (p & b & Source & Uniform).
  exists p,b. split;[assumption|]. intros test Check pick fuel outer.
  destruct (tree_profile _ _ _ _ _ _ (trace_prediction _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good)
    test Check pick fuel outer) as (plan & _ & Eq).
  destruct (Uniform (scripted plan)) as (t & Heap & High & Done).
  exists t. split;[assumption|]. split;[assumption|]. intros. now rewrite Eq,Done.
Qed.

Section Observed.
Variables (E : platform) (f : func) (env : environment) (M : heap) (n : nat)
  (i : BinNums.positive) (es : list expr) (p : option rv).
Hypothesis All : family_delivery E f env M n i es p.

Theorem family_defined : forall test, tested_children E f env es test ->
  forall pick fuel outer d,
    nested_policy E f env i es test pick fuel outer d (State M n) <> Some Undefined /\
    nested_policy E f env i es test pick fuel outer d (State M n) <> Some Terminated.
Proof.
  intros test Check pick fuel. exact (policies_defined _ _ _ _ _ _ (All test Check pick fuel)).
Qed.

Theorem family_frame : forall test, tested_children E f env es test ->
  forall pick fuel outer d o, nested_policy E f env i es test pick fuel outer d (State M n) = Some o ->
    exists t, answer_state o = Some t /\ memory t = M /\ n <= next t.
Proof.
  intros test Check pick fuel. exact (policies_frame _ _ _ _ _ _ (All test Check pick fuel)).
Qed.

Theorem family_agreement : forall test test', tested_children E f env es test ->
  tested_children E f env es test' -> forall pick pick' fuel fuel' outer outer' d h o v,
  nested_policy E f env i es test pick fuel outer d (State M n) = Some o ->
  nested_policy E f env i es test' pick' fuel' outer' h (State M n) = Some v ->
  ~ refusal o -> ~ refusal v ->
  exists t u, o = response p t /\ v = response p u /\ memory t = memory u.
Proof.
  intros test test' Left Right pick pick' fuel fuel' outer outer' d h o v.
  exact (deliveries_agree E M n p _ _ d h o v
    (All test Left pick fuel outer) (All test' Right pick' fuel' outer')).
Qed.

Theorem family_observable : forall test, tested_children E f env es test ->
  forall pick fuel outer d o, nested_policy E f env i es test pick fuel outer d (State M n) = Some o ->
  ~refusal o -> answer_of o = p /\ forall q, family_delivery E f env M n i es q -> q = p.
Proof.
  intros test Check pick fuel outer d o Done Ok. split.
  - destruct (delivery_model _ _ _ _ _ (delivered_exit _ _ _ _ _ (All test Check pick fuel outer) _ _ Done))
      as [[Fail _]|[_ Eq]];[contradiction|assumption].
  - intros q Other. exact (policies_unique _ _ _ _ _ _ (All test Check pick fuel) outer d o Done Ok q
      (Other test Check pick fuel)).
Qed.

Theorem family_hidden : forall q, q <> p -> family_delivery E f env M n i es q ->
  forall test, tested_children E f env es test -> forall pick fuel outer,
    exists b t e, cutoff (nested_policy E f env i es test pick fuel outer) (State M n) b (Raised t e) /\
      memory t = M /\ n <= next t /\ only_allocation e /\ served E e.
Proof.
  intros q Different Other test Check pick fuel.
  exact (policies_hidden _ _ _ _ _ _ (All test Check pick fuel) q Different (Other test Check pick fuel)).
Qed.
End Observed.
