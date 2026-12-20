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
From CppL Require Import NativeKernelOrderInspection NativeKernelInspectionSoundness NativeKernelNestedLocations NativeKernelTreeMatch.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Section Audit.
Variables (E : platform) (f : func) (env : environment) (i : BinNums.positive)
  (es : list expr) (s : state).
Variable accept : state -> rv -> bool.
Variable allow : state -> exception_kind -> bool.

Definition check_call := examine accept allow (outer_args E f env es) (kernel E i) s.
Definition check_tree test pick fuel :=
  examine accept allow (nested_args E f env es test pick fuel) (kernel E i) s.
Definition safe_trees :=
  forall test, tested_children E f env es test -> forall pick fuel outer j o,
  nested_policy E f env i es test pick fuel outer j s = Some o -> permitted_answer accept allow o.

Theorem tree_check_exact : forall test, tested_children E f env es test -> forall pick fuel d,
  check_call d = check_tree test pick fuel d.
Proof.
  intros test Check pick fuel. exact (examine_transport accept allow _ (kernel E i) s _ (kernel E i)
    (tested_slots _ _ _ _ _ pick fuel Check) (fun _ _ _ => eq_refl)).
Qed.

Theorem tree_issue : forall d plan reason, check_call d = Some (plan,reason) ->
  valid_positions (length (outer_args E f env es)) plan /\ reason <> AcceptedAnswer /\
  forall test, tested_children E f env es test -> forall pick fuel,
    inspect accept allow (nested_policy E f env i es test pick fuel (scripted plan) d s) = reason.
Proof.
  intros * Issue. destruct (examine_issue _ _ _ _ _ _ _ _ Issue) as [Valid [Bad Reject]].
  split;[assumption|]. split;[assumption|]. intros test Check pick fuel.
  rewrite <- (nested_script E f env i es s _ Check). exact Bad.
Qed.

Theorem tree_success : forall d, check_call d = None -> ready_every_tree E f env i es s d.
Proof.
  intros * Pass. apply every_tree_iff. exact (examined_ready _ _ _ _ _ d Pass).
Qed.

Theorem tree_check_complete : safe_trees -> forall d, ready_every_tree E f env i es s d ->
  check_call d = None.
Proof.
  intros Safe d Ready.
  rewrite (tree_check_exact _ (test_reads _ _ _ _) basic_picker 0).
  apply safe_examine.
  - exact (Safe _ (test_reads _ _ _ _) basic_picker 0).
  - exact (Ready _ (test_reads _ _ _ _) basic_picker 0).
Qed.

Hypothesis Good : valid_environment E env.
Hypothesis Clean : forallb clean_expr es = true.

Theorem tree_safe : forall d, check_call d = None -> safe_trees.
Proof.
  intros * Pass test Check pick fuel.
  rewrite (tree_check_exact _ Check pick fuel) in Pass.
  exact (examined_safe accept allow _ (kernel E i) s
    (policy_stability E _ _ (tested_depths E f env es test pick fuel Good Clean Check)
      (kernel_valid E i)) d Pass).
Qed.

Theorem tree_check_criterion : forall d, check_call d = None <->
  ready_every_tree E f env i es s d /\ safe_trees.
Proof.
  intros. split.
  - intro Pass. exact (conj (tree_success _ Pass) (tree_safe _ Pass)).
  - intros [Ready Safe]. exact (tree_check_complete Safe _ Ready).
Qed.

Theorem tree_safe_defined : forall d, check_call d = None ->
  forall test, tested_children E f env es test -> forall pick fuel outer j,
    nested_policy E f env i es test pick fuel outer j s <> Some Undefined /\
    nested_policy E f env i es test pick fuel outer j s <> Some Terminated.
Proof.
  intros * Pass test Check pick fuel outer j. split;intro Bad;
    exact (tree_safe _ Pass test Check pick fuel outer j _ Bad).
Qed.

Theorem tree_optimal_check : forall d, check_call d = None ->
  forall j, check_call j = None <-> call_scan E f env i es s d <= j.
Proof.
  intros * Pass.
  exact (examined_optimal accept allow _ (kernel E i) s
    (policy_stability E _ _ (arguments_valid E (scope_of f) env es Good Clean) (kernel_valid E i))
    d Pass).
Qed.

Theorem tree_failure_permanent : forall d plan reason, check_call d = Some (plan,reason) ->
  reason <> NeedDepth -> forall test, tested_children E f env es test ->
    forall pick fuel j, check_tree test pick fuel j <> None.
Proof.
  intros * Bad Done test Check pick fuel j.
  rewrite <- (tree_check_exact _ Check).
  exact (failure_permanent accept allow _ (kernel E i) s
    (policy_stability E _ _ (arguments_valid E (scope_of f) env es Good Clean) (kernel_valid E i))
    d plan reason Bad Done j).
Qed.
End Audit.
