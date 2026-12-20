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


Theorem nested_adaptive_replay : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  forall test, tested_children E f env es test -> forall pick fuel outer,
    finite_replay E t r (State M n) (nested_policy E f env i es test pick fuel outer).
Proof.
  intros * Owner Fresh Input Good Src test Check pick fuel outer.
  destruct (tree_profile _ _ _ _ _ _ (trace_recorded _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src)
    test Check pick fuel outer) as (p & _ & Eq).
  exact (transfer_finite E _ _ _ _ _ (fun j => eq_sym (Eq j))
    (recorded_adaptive _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src (scripted p))).
Qed.

Theorem nested_adaptive_uniform : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  exists b, forall test, tested_children E f env es test -> forall pick fuel outer,
  exists o, concrete_exit E t r o /\
    forall j, b <= j -> nested_policy E f env i es test pick fuel outer j (State M n) = Some o.
Proof.
  intros * Owner Fresh Input Good Src.
  destruct (recorded_uniform _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src) as [b Bound].
  exists b. intros test Check pick fuel outer.
  destruct (tree_profile _ _ _ _ _ _ (trace_recorded _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src)
    test Check pick fuel outer) as (p & _ & Eq).
  destruct (Bound (scripted p)) as (o & Exit & Done).
  exists o. split;[assumption|]. intros. now rewrite Eq,Done.
Qed.

Theorem nested_adaptive_defined : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  forall test, tested_children E f env es test -> forall pick fuel outer,
  forall j,
    nested_policy E f env i es test pick fuel outer j (State M n) <> Some Undefined /\
    nested_policy E f env i es test pick fuel outer j (State M n) <> Some Terminated.
Proof.
  intros * Owner Fresh Input Good Src test Check pick fuel outer.
  exact (finite_defined _ _ _ _ _ (nested_adaptive_replay _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src test Check pick fuel outer)).
Qed.

Theorem nested_adaptive_cutoffs : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  exists b, forall test, tested_children E f env es test -> forall pick fuel outer,
    exists h o, h <= b /\ concrete_exit E t r o /\
      cutoff (nested_policy E f env i es test pick fuel outer) (State M n) h o.
Proof.
  intros * Owner Fresh Input Good Src.
  destruct (recorded_cutoffs _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src) as [b Bound].
  exists b. intros test Check pick fuel outer.
  destruct (tree_profile _ _ _ _ _ _ (trace_recorded _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src)
    test Check pick fuel outer) as (p & _ & Eq).
  destruct (Bound (scripted p)) as (h & o & Le & Cut & Exit).
  exists h,o. split;[assumption|]. split;[assumption|]. intro. now rewrite Eq,Cut.
Qed.

Theorem nested_adaptive_agreement : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  forall test test', tested_children E f env es test -> tested_children E f env es test' ->
  forall pick pick' fuel fuel' outer outer' a b u v x y,
    nested_policy E f env i es test pick fuel outer a (State M n) = Some (Returned u x) ->
    nested_policy E f env i es test' pick' fuel' outer' b (State M n) = Some (Returned v y) ->
    memory u = memory v /\ x = y.
Proof.
  intros * Owner Fresh Input Good Src test test' Check Other pick pick' fuel fuel' outer outer'.
  pose proof (nested_adaptive_replay _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src) as All.
  exact (finite_agreement _ _ _ _ _ _ (All test Check pick fuel outer) (All test' Other pick' fuel' outer')).
Qed.

Theorem nested_adaptive_origin : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  forall test, tested_children E f env es test -> forall pick fuel outer,
  let us := nested_args E f env es test pick fuel in
  (exists u e, argument_failure outer us (kernel E i) (State M n) u e /\ replay_refusal E t u e) \/
  (exists o, body_exit outer us (kernel E i) (State M n) o /\ concrete_exit E t r o).
Proof.
  intros * Owner Fresh Input Good Src test Check pick fuel outer.
  pose proof (body_site_clean id f i es Owner (recorded_member _ _ _ _ _ _ Input)) as Clean.
  exact (located_exit E t r _ outer _ (kernel E i)
    (tested_depths E f env es test pick fuel Good Clean Check) (kernel_valid E i)
    (nested_adaptive_replay _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src test Check pick fuel outer)).
Qed.

Theorem nested_adaptive_granted : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  always_allocates E ->
  exists b, forall test, tested_children E f env es test -> forall pick fuel outer,
    exists u, memory u = memory t /\
      forall j, b <= j -> nested_policy E f env i es test pick fuel outer j (State M n) =
        Some (Returned u r).
Proof.
  intros * Owner Fresh Input Good Src Grant.
  destruct (nested_adaptive_uniform _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src) as [b Bound].
  exists b. intros test Check pick fuel outer.
  destruct (Bound test Check pick fuel outer) as (o & [Exit Served] & Done).
  destruct Exit as [u Same|u e Same Fail];[now exists u|].
  exfalso. exact (Grant e Fail Served).
Qed.
