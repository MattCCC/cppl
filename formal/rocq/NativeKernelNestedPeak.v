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
From CppL Require Import NativeKernelNestedThresholds.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition basic_picker : picker := fun _ _ => left_to_right.

Theorem every_tree_iff : forall E f env i es s d,
  ready_every_tree E f env i es s d <-> call_ready E f env i es s d.
Proof.
  intros. split.
  - intros All. exact (proj2 (nested_ready E f env i es s _ (test_reads _ _ _ _) basic_picker 0 d)
      (All _ (test_reads _ _ _ _) basic_picker 0)).
  - intros Ready test Check pick fuel.
    exact (proj1 (nested_ready _ _ _ _ _ _ test Check pick fuel d) Ready).
Qed.

Definition tree_peak E f env i es s plan b o :=
  valid_positions (length (outer_args E f env es)) plan /\
  (forall j, ready_every_tree E f env i es s j <-> b <= j) /\
  forall test, tested_children E f env es test -> forall pick fuel,
    cutoff (nested_policy E f env i es test pick fuel (scripted plan)) s b o.

Theorem inherit_peak : forall E f env i es s plan b o,
  valid_positions (length (outer_args E f env es)) plan ->
  cutoff (adaptive_call E f env i es (scripted plan)) s b o ->
  (forall j, call_ready E f env i es s j <-> b <= j) ->
  tree_peak E f env i es s plan b o.
Proof.
  intros * Valid Cut Sharp. split;[assumption|]. split.
  - intro j. now rewrite every_tree_iff,Sharp.
  - intros test Check pick fuel.
    exact (proj1 (nested_script_cutoff E f env i es s test Check pick fuel plan b o) Cut).
Qed.

Theorem tree_peak_recorded : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  exists plan b o, tree_peak E f env i es (State M n) plan b o /\ concrete_exit E t r o.
Proof.
  intros * Owner Fresh Input Good Src.
  destruct (recorded_peak _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src)
    as (b & p & o & Valid & Exit & Cut & Sharp).
  exists p,b,o. split;[exact (inherit_peak _ _ _ _ _ _ _ _ _ Valid Cut Sharp)|assumption].
Qed.

Theorem tree_peak_predicted : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p plan b o, delivers E M n p (row_source E f env i es) /\
    tree_peak E f env i es (State M n) plan b o /\ delivery E M n p o.
Proof.
  intros * Owner Member Fresh Inputs Good.
  destruct (prediction_peak _ _ _ _ _ _ _ _ Owner Member Fresh Inputs Good) as (p & plan & b & o & Valid & Source & Cut & Exit & Sharp).
  exists p,plan,b,o. split;[assumption|]. split;[|assumption].
  exact (inherit_peak _ _ _ _ _ _ _ _ _ Valid Cut Sharp).
Qed.

Theorem tree_peak_unique : forall E f env i es s p q b c o a,
  tree_peak E f env i es s p b o -> tree_peak E f env i es s q c a -> b = c.
Proof.
  intros * [_ [B _]] [_ [C _]].
  apply Nat.le_antisymm;[apply (proj1 (B c)),(proj2 (C c))|apply (proj1 (C b)),(proj2 (B b))];lia.
Qed.

Theorem tree_peak_misses : forall E f env i es s p b o, tree_peak E f env i es s p b o ->
  forall j, j < b -> forall test, tested_children E f env es test -> forall pick fuel,
    nested_policy E f env i es test pick fuel (scripted p) j s = None.
Proof.
  intros * [_ [_ Cut]] j Low test Check pick fuel.
  rewrite (Cut test Check pick fuel). apply Nat.leb_gt in Low. now rewrite Low.
Qed.

Theorem tree_peak_completes : forall E f env i es s p b o, tree_peak E f env i es s p b o ->
  forall j, b <= j -> forall test, tested_children E f env es test ->
    forall pick fuel outer, exists a, nested_policy E f env i es test pick fuel outer j s = Some a.
Proof.
  intros * [_ [Sharp _]] j High test Check pick fuel outer.
  exact (proj2 (Sharp j) High test Check pick fuel outer).
Qed.

Theorem tree_peak_scan : forall E f env i es s p b o, tree_peak E f env i es s p b o ->
  valid_environment E env -> forallb clean_expr es = true ->
  forall limit, b <= limit -> forall test, tested_children E f env es test -> forall pick fuel,
  scan_depth rv (nested_args E f env es test pick fuel) (kernel E i) s limit = b.
Proof.
  intros * [_ [Sharp _]] Good Clean limit High test Check pick fuel.
  rewrite <- (nested_scan E f env i es s test Check pick fuel limit).
  assert (Ready : call_ready E f env i es s limit) by (rewrite <- every_tree_iff,Sharp;assumption).
  pose proof (call_scan_exact E f env i es s Good Clean limit Ready) as Exact.
  apply Nat.le_antisymm.
  - apply (proj1 (Exact b)). now rewrite <- every_tree_iff,Sharp.
  - apply (proj1 (Sharp _)). rewrite every_tree_iff,Exact. reflexivity.
Qed.
