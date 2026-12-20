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
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition nested_args E f env es test pick fuel :=
  switched_arguments E (kernel E) f env test pick fuel es.
Definition outer_args E f env es := entry_roles E (kernel E) f env es.
Definition nested_policy E f env i es test pick fuel outer :=
  adaptive_order rv outer (nested_args E f env es test pick fuel) (kernel E i).

Theorem tested_aligned : forall E f env es test pick fuel,
  tested_children E f env es test ->
  aligned (outer_args E f env es) (nested_args E f env es test pick fuel).
Proof.
  intros * [Always|[-> Seen]].
  - exact (switched_slots E (kernel E) f env test pick fuel es Always).
  - exact (replayed_arguments E (kernel E) f env pick fuel es Seen).
Qed.

Theorem tested_slots : forall E f env es test pick fuel,
  tested_children E f env es test ->
  same_slots (outer_args E f env es) (nested_args E f env es test pick fuel).
Proof. intros. apply aligned_slots. now apply tested_aligned. Qed.

Theorem between_tests : forall E f env es test test' pick pick' fuel fuel',
  tested_children E f env es test -> tested_children E f env es test' ->
  same_slots (nested_args E f env es test pick fuel) (nested_args E f env es test' pick' fuel').
Proof.
  intros * L R. exact (slots_trans _ _ (slots_sym _ _ (tested_slots _ _ _ _ _ pick fuel L))
    _ (tested_slots _ _ _ _ _ pick' fuel' R)).
Qed.

Theorem tested_depths : forall E f env es test pick fuel,
  valid_environment E env -> forallb clean_expr es = true -> tested_children E f env es test ->
  valid_arguments E (nested_args E f env es test pick fuel).
Proof.
  intros * Good Clean Test.
  assert (Args : valid_arguments E (outer_args E f env es)).
  { exact (arguments_valid E (scope_of f) env es Good Clean). }
  pose proof (tested_slots _ _ _ _ _ pick fuel Test) as Both.
  revert Both Args. generalize (outer_args E f env es),(nested_args E f env es test pick fuel).
  intros us vs Slots.
  induction Slots as [|u v xs ys Eq _ IH];intros Valid;[constructor|].
  apply Forall_cons_iff in Valid as [First Rest]. constructor;[|now apply IH].
  intros d j Le s. specialize (First d j Le s).
  rewrite <- (Eq d s),<- (Eq j s). exact First.
Qed.

Theorem tested_policy_valid : forall E f env i es test pick fuel outer,
  valid_environment E env -> forallb clean_expr es = true -> tested_children E f env es test ->
  depths_valid E (nested_policy E f env i es test pick fuel outer).
Proof.
  intros * Good Clean Test. exact (adaptive_valid E outer _ (kernel E i)
    (tested_depths _ _ _ _ _ pick fuel Good Clean Test) (kernel_valid E i)).
Qed.

Theorem nested_coupled : forall E f env i es test pick fuel p q,
  tested_children E f env es test -> coupled p q ->
  interchangeable (adaptive_call E f env i es p) (nested_policy E f env i es test pick fuel q).
Proof.
  intros * Test C.
  exact (coupled_order rv p q _ _ C (tested_slots _ _ _ _ _ pick fuel Test)
    (kernel E i) (kernel E i) (fun _ _ _ => eq_refl)).
Qed.

Theorem nested_coupled_trace : forall E f env es test pick fuel p q s,
  tested_children E f env es test -> coupled p q ->
  same_trace p (outer_args E f env es) q (nested_args E f env es test pick fuel) s.
Proof.
  intros * Test C. exact (trace_coupling _ _ _ _ C (tested_slots _ _ _ _ _ pick fuel Test) s).
Qed.

Theorem nested_state_choice : forall E f env i es test pick fuel policy,
  tested_children E f env es test ->
  interchangeable (adaptive_call E f env i es (state_choice policy))
    (nested_policy E f env i es test pick fuel (state_choice policy)).
Proof. intros. apply nested_coupled;[assumption|apply coupled_state]. Qed.

Theorem nested_observation : forall E f env i es test pick fuel d policy,
  tested_children E f env es test ->
  interchangeable (adaptive_call E f env i es (observed_choice d policy))
    (nested_policy E f env i es test pick fuel (observed_choice d policy)).
Proof. intros. apply nested_coupled;[assumption|apply coupled_observed]. Qed.
