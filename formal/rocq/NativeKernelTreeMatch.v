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
From CppL Require Import NativeKernelTraceOrigin NativeKernelDeliveryOrigin.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Theorem matched_location : forall p us q vs s k o, same_slots us vs -> same_trace p us q vs s ->
  (located p us k s o <-> located q vs k s o).
Proof.
  intros * Both Same. destruct o;cbn [located];try reflexivity.
  - exact (trace_origin_iff _ _ _ _ _ _ _ Both Same).
  - rewrite (trace_origin_iff _ _ _ _ _ _ _ Both Same),(trace_failure_iff _ _ _ _ _ _ _ _ Same).
    reflexivity.
Qed.

(* One script works at every tested tree, for all continuations and for
   each interruption point. The child schedule can vary between tests. *)
Definition tree_match E f env es s test pick fuel outer plan :=
  valid_positions (length (outer_args E f env es)) plan /\
  forall other, tested_children E f env es other -> forall choice budget,
    same_trace outer (nested_args E f env es test pick fuel)
      (scripted plan) (nested_args E f env es other choice budget) s.

Theorem matching_script : forall E f env i es s,
  trace_family E f env i es s -> forall test, tested_children E f env es test ->
    forall pick fuel outer, exists plan, tree_match E f env es s test pick fuel outer plan.
Proof.
  intros * Family test Check pick fuel outer.
  exact (retarget_tree _ _ _ _ _ _ Family test Check pick fuel outer).
Qed.

Section Match.
Variables (E : platform) (f : func) (env : environment) (es : list expr) (s : state)
  (test : site -> bool) (pick : picker) (fuel : nat) (outer : next_pick) (plan : list nat).
Hypothesis Check : tested_children E f env es test.
Hypothesis Matched : tree_match E f env es s test pick fuel outer plan.
Variables (other : site -> bool) (choice : picker) (budget : nat).
Hypothesis Test : tested_children E f env es other.

Let us := nested_args E f env es test pick fuel.
Let vs := nested_args E f env es other choice budget.

Theorem match_location : forall k o, located outer us k s o <-> located (scripted plan) vs k s o.
Proof.
  intros. exact (matched_location _ _ _ _ _ _ _ (between_tests E f env es test other pick choice
    fuel budget Check Test) (proj2 Matched other Test choice budget)).
Qed.

Theorem match_argument_exit : forall k t e,
  argument_failure outer us k s t e <-> argument_failure (scripted plan) vs k s t e.
Proof.
  intros. exact (trace_failure_iff _ _ _ _ _ _ _ _ (proj2 Matched other Test choice budget)).
Qed.

Theorem match_body_exit : forall k o,
  body_exit outer us k s o <-> body_exit (scripted plan) vs k s o.
Proof.
  intros. exact (trace_origin_iff _ _ _ _ _ _ _ (between_tests E f env es test other pick choice
    fuel budget Check Test) (proj2 Matched other Test choice budget)).
Qed.

Theorem match_parameters : forall d v args,
  invoked outer us d s v args <-> invoked (scripted plan) vs d s v args.
Proof.
  exact (trace_invoked _ _ _ _ _ (proj2 Matched other Test choice budget)).
Qed.

Theorem match_next : forall d v args, invoked outer us d s v args ->
  forall A k, adaptive_order A (scripted plan) vs k d s = k args d v.
Proof.
  intros * Run. exact (probe_continue _ _ _ _ _ _ (proj1 (match_parameters d v args) Run)).
Qed.

Theorem match_stop : forall d cause, stopped outer us d s cause ->
  first_stop d s (touched (itinerary (scripted plan) vs d s) vs) cause.
Proof.
  exact (trace_first_stop _ _ _ _ _ (proj2 Matched other Test choice budget)).
Qed.

Theorem match_exact_cutoff : forall i n o,
  cutoff (nested_policy E f env i es test pick fuel outer) s n o <->
    cutoff (nested_policy E f env i es other choice budget (scripted plan)) s n o.
Proof.
  intros. exact (trace_call_cut _ _ _ _ _ (proj2 Matched other Test choice budget) (kernel E i) n o).
Qed.

Theorem match_argument_threshold : forall n o,
  argument_cut outer us s n o <-> argument_cut (scripted plan) vs s n o.
Proof.
  exact (trace_argument_cut _ _ _ _ _ (proj2 Matched other Test choice budget)).
Qed.

End Match.
