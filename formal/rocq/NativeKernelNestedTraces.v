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

Definition trace_family E f env i es s :=
  steady_arguments (outer_args E f env es) /\
  by_arrangement rv (outer_args E f env es) (kernel E i) s (eventually_answers rv).

Theorem trace_recorded : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  trace_family E f env i es (State M n).
Proof.
  intros * Owner Fresh Input Good Src.
  pose proof (body_site_clean id f i es Owner (recorded_member _ _ _ _ _ _ Input)) as Clean.
  pose proof (arguments_valid E (scope_of f) env es Good Clean) as Valid.
  split;[exact (valid_steady E _ Valid)|].
  intros order run Arr.
  destruct (proj1 (recorded_replays _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src order run Arr))
    as (h & o & Done).
  pose proof (arranged_valid E _ _ _ Arr Valid (kernel E i) (kernel_valid E i)) as ValidRun.
  exists h. intros j High. exists o. exact (valid_persistent E _ ValidRun h _ _ Done j High).
Qed.

Theorem trace_prediction : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  trace_family E f env i es (State M n).
Proof.
  intros * Owner Member Fresh Inputs Good.
  pose proof (body_site_clean id f i es Owner Member) as Clean.
  pose proof (arguments_valid E (scope_of f) env es Good Clean) as Valid.
  destruct (prediction_orders _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & _ & All).
  split;[exact (valid_steady E _ Valid)|].
  exact (classified_answers _ _ _ _ All).
Qed.

Section Schedules.
Variables (E : platform) (f : func) (env : environment) (i : BinNums.positive)
  (es : list expr) (s : state).
Hypothesis Family : trace_family E f env i es s.

Theorem tested_trace : forall test, tested_children E f env es test ->
  forall pick fuel outer, exists plan, valid_positions (length (outer_args E f env es)) plan /\
    same_trace outer (nested_args E f env es test pick fuel)
      (scripted plan) (outer_args E f env es) s.
Proof.
  intros test Check pick fuel. exact (slot_traces _ _ _ _ _
    (tested_slots _ _ _ _ _ pick fuel Check) (proj1 Family) (proj2 Family)).
Qed.

Theorem source_trace : forall outer, exists plan,
  valid_positions (length (outer_args E f env es)) plan /\
  same_trace outer (outer_args E f env es) (scripted plan) (outer_args E f env es) s.
Proof.
  exact (slot_traces _ _ _ _ _ (slots_refl _) (proj1 Family) (proj2 Family)).
Qed.

Theorem one_plan_all_trees : forall outer, exists plan,
  valid_positions (length (outer_args E f env es)) plan /\
  forall test, tested_children E f env es test -> forall pick fuel,
    same_trace outer (outer_args E f env es) (scripted plan) (nested_args E f env es test pick fuel) s.
Proof.
  intros outer. destruct (source_trace outer) as (p & Good & Trace).
  exists p. split;[assumption|]. intros test Check pick fuel.
  exact (same_trace_trans _ _ _ _ _ _ _ Trace
    (nested_coupled_trace E f env es test pick fuel _ _ s Check (coupled_scripted p))).
Qed.

Theorem retarget_tree : forall test, tested_children E f env es test ->
  forall pick fuel outer, exists plan, valid_positions (length (outer_args E f env es)) plan /\
    forall other, tested_children E f env es other -> forall choice budget,
    same_trace outer (nested_args E f env es test pick fuel)
      (scripted plan) (nested_args E f env es other choice budget) s.
Proof.
  intros test Check pick fuel outer.
  destruct (tested_trace _ Check pick fuel outer) as (p & Valid & Same).
  exists p. split;[assumption|]. intros other Test choice budget.
  exact (same_trace_trans _ _ _ _ _ _ _ Same
    (nested_coupled_trace E f env es other choice budget _ _ s Test (coupled_scripted p))).
Qed.

Theorem tree_profile : forall test, tested_children E f env es test ->
  forall pick fuel outer, exists plan, valid_positions (length (outer_args E f env es)) plan /\
    forall d, nested_policy E f env i es test pick fuel outer d s =
      adaptive_call E f env i es (scripted plan) d s.
Proof.
  intros test Check pick fuel outer.
  destruct (tested_trace _ Check pick fuel outer) as (p & Good & Same).
  exists p. split;[assumption|]. intros d. exact (proj2 (Same d) rv (kernel E i)).
Qed.

Theorem tree_effects : forall test, tested_children E f env es test ->
  forall pick fuel outer, exists plan, valid_positions (length (outer_args E f env es)) plan /\
    forall d, let us := nested_args E f env es test pick fuel in
      let vs := outer_args E f env es in
      probe outer us d s = probe (scripted plan) vs d s /\
      same_slots (touched (itinerary outer us d s) us) (touched (itinerary (scripted plan) vs d s) vs) /\
      same_slots (pending (itinerary outer us d s) us) (pending (itinerary (scripted plan) vs d s) vs).
Proof.
  intros test Check pick fuel outer.
  destruct (tested_trace _ Check pick fuel outer) as (p & Good & Same).
  exists p. split;[assumption|]. intros d us vs. split.
  - exact (trace_probes _ _ _ _ _ Same d).
  - exact (trace_touched _ _ _ _ _ Same (slots_sym _ _ (tested_slots _ _ _ _ _ pick fuel Check)) d).
Qed.

Theorem all_tree_profiles : forall P, respects_profile rv P ->
  forall test, tested_children E f env es test -> forall pick fuel,
    (forall outer, P (profile rv s (adaptive_call E f env i es outer))) <->
    (forall outer, P (profile rv s (nested_policy E f env i es test pick fuel outer))).
Proof.
  intros P Respect test Check pick fuel.
  exact (slots_policy rv _ _ (kernel E i) (kernel E i) s P
    (tested_slots _ _ _ _ _ pick fuel Check) (fun _ _ _ => eq_refl)
    (proj1 Family) (proj2 Family) Respect).
Qed.

End Schedules.
