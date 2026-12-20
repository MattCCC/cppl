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
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition ready_tree E f env i es s test pick fuel :=
  all_at rv (nested_args E f env es test pick fuel) (kernel E i) s.
Definition ready_every_tree E f env i es s d :=
  forall test, tested_children E f env es test -> forall pick fuel,
    ready_tree E f env i es s test pick fuel d.

Section Thresholds.
Variables (E : platform) (f : func) (env : environment) (i : BinNums.positive)
  (es : list expr) (s : state).

Theorem nested_depth_check : forall test, tested_children E f env es test ->
  forall pick fuel d,
    check_depth rv (outer_args E f env es) (kernel E i) s d =
    check_depth rv (nested_args E f env es test pick fuel) (kernel E i) s d.
Proof.
  intros test Check pick fuel. exact (slots_depth_check rv _ _ (kernel E i) (kernel E i) s
    (tested_slots _ _ _ _ _ pick fuel Check) (fun _ _ _ => eq_refl)).
Qed.

Theorem nested_scan : forall test, tested_children E f env es test ->
  forall pick fuel d,
    call_scan E f env i es s d =
    scan_depth rv (nested_args E f env es test pick fuel) (kernel E i) s d.
Proof.
  intros test Check pick fuel. exact (slots_scan rv _ _ (kernel E i) (kernel E i) s
    (tested_slots _ _ _ _ _ pick fuel Check) (fun _ _ _ => eq_refl)).
Qed.

Theorem nested_ready : forall test, tested_children E f env es test ->
  forall pick fuel d,
    call_ready E f env i es s d <-> ready_tree E f env i es s test pick fuel d.
Proof.
  intros test Check pick fuel. exact (slots_ready rv _ _ (kernel E i) (kernel E i) s
    (tested_slots _ _ _ _ _ pick fuel Check) (fun _ _ _ => eq_refl)).
Qed.

Theorem nested_ready_pair : forall test test', tested_children E f env es test ->
  tested_children E f env es test' -> forall pick pick' fuel fuel' d,
    ready_tree E f env i es s test pick fuel d <->
    ready_tree E f env i es s test' pick' fuel' d.
Proof.
  intros * Left Right pick pick' fuel fuel' d.
  rewrite <- (nested_ready _ Left),<- (nested_ready _ Right). reflexivity.
Qed.

Theorem nested_missing : forall d plan,
  check_depth rv (outer_args E f env es) (kernel E i) s d = Some plan ->
  valid_positions (length (outer_args E f env es)) plan /\
  forall test, tested_children E f env es test -> forall pick fuel,
    nested_policy E f env i es test pick fuel (scripted plan) d s = None.
Proof.
  intros * Bad. split;[exact (proj1 (check_counterexample _ _ _ _ _ _ Bad))|].
  intros test Check pick fuel. rewrite (nested_depth_check _ Check pick fuel d) in Bad.
  exact (proj2 (check_counterexample _ _ _ _ _ _ Bad)).
Qed.

Theorem nested_script : forall test, tested_children E f env es test ->
  forall pick fuel plan d,
    adaptive_call E f env i es (scripted plan) d s =
    nested_policy E f env i es test pick fuel (scripted plan) d s.
Proof.
  intros test Check pick fuel plan d.
  exact (nested_coupled E f env i es test pick fuel _ _ Check (coupled_scripted plan) d s).
Qed.

Theorem nested_script_cutoff : forall test, tested_children E f env es test ->
  forall pick fuel plan n o,
    cutoff (adaptive_call E f env i es (scripted plan)) s n o <->
    cutoff (nested_policy E f env i es test pick fuel (scripted plan)) s n o.
Proof.
  intros test Check pick fuel plan n o. split;intros Cut d;
    [rewrite <- (nested_script _ Check)|rewrite (nested_script _ Check pick fuel)];apply Cut.
Qed.

Theorem nested_scan_exact : valid_environment E env -> forallb clean_expr es = true ->
  forall limit, call_ready E f env i es s limit ->
  forall test, tested_children E f env es test -> forall pick fuel d,
    ready_tree E f env i es s test pick fuel d <-> call_scan E f env i es s limit <= d.
Proof.
  intros Good Clean limit Ready test Check pick fuel d.
  rewrite <- (nested_ready test Check).
  exact (call_scan_exact E f env i es s Good Clean limit Ready d).
Qed.

End Thresholds.
