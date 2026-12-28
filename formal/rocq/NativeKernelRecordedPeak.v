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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Definition call_ready E f env i es s :=
  all_at rv (entry_roles E (kernel E) f env es) (kernel E i)
    (NativeCxxOrderBridge.started (entry_roles E (kernel E) f env es) s).
Definition call_scan E f env i es s :=
  scan_depth rv (entry_roles E (kernel E) f env es) (kernel E i)
    (NativeCxxOrderBridge.started (entry_roles E (kernel E) f env es) s).

Theorem recorded_ready : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  exists limit, call_ready E f env i es (State M n) limit.
Proof.
  intros * Owner Fresh Input Good Src.
  destruct (recorded_uniform _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src) as [bound Uniform].
  exists bound. intro pick. destruct (Uniform pick) as (o & _ & Done).
  exists o. exact (Done bound (le_n _)).
Qed.

Theorem call_scan_exact : forall E f env i es s,
  valid_environment E env -> forallb clean_expr es = true ->
  forall limit, call_ready E f env i es s limit ->
  forall j, call_ready E f env i es s j <-> call_scan E f env i es s limit <= j.
Proof.
  intros * Good Clean limit Ready.
  exact (scan_optimal rv _ (kernel E i) (NativeCxxOrderBridge.started (entry_roles E (kernel E) f env es) s)
    (policy_stability E _ _ (arguments_valid E (scope_of f) env es Good Clean) (kernel_valid E i))
    limit Ready).
Qed.

Theorem call_scan_independent : forall E f env i es s,
  valid_environment E env -> forallb clean_expr es = true ->
  forall a b, call_ready E f env i es s a -> call_ready E f env i es s b ->
  call_scan E f env i es s a = call_scan E f env i es s b.
Proof.
  intros * Good Clean.
  exact (scan_unique rv _ (kernel E i) (NativeCxxOrderBridge.started (entry_roles E (kernel E) f env es) s)
    (policy_stability E _ _ (arguments_valid E (scope_of f) env es Good Clean) (kernel_valid E i))).
Qed.

Theorem recorded_peak : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  exists bound plan o, valid_positions (length (entry_roles E (kernel E) f env es)) plan /\
    concrete_exit E t r o /\ cutoff (adaptive_call E f env i es (scripted plan)) (State M n) bound o /\
    forall j, call_ready E f env i es (State M n) j <-> bound <= j.
Proof.
  intros * Owner Fresh Input Good Src.
  pose proof (body_site_clean id f i es Owner (recorded_member _ _ _ _ _ _ Input)) as Clean.
  pose proof (arguments_valid E (scope_of f) env es Good Clean) as Valid.
  destruct (recorded_ready _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src) as [limit Ready].
  destruct (scan_script E _ (kernel E i)
    (NativeCxxOrderBridge.started (entry_roles E (kernel E) f env es) (State M n))
    Valid (kernel_valid E i) limit Ready) as (p & o & Plan & Cut).
  set (b := call_scan E f env i es (State M n) limit).
  assert (Chosen : cutoff (adaptive_call E f env i es (scripted p)) (State M n) b o).
  { intros j. unfold adaptive_call,policy_call,NativeCxxOrderBridge.begun_run.
    rewrite (compiled_replay rv p _ Plan). exact (Cut j). }
  exists b,p,o. split;[exact Plan|]. split.
  - exact (proj2 (recorded_adaptive _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src (scripted p)) b o
      (cutoff_start _ _ _ _ Chosen)).
  - split;[exact Chosen|]. exact (call_scan_exact E f env i es _ Good Clean limit Ready).
Qed.

Theorem recorded_depth_witness : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  exists plan o, valid_positions (length (entry_roles E (kernel E) f env es)) plan /\
    concrete_exit E t r o /\
    forall j, adaptive_call E f env i es (scripted plan) j (State M n) = Some o <->
      forall pick, exists a, adaptive_call E f env i es pick j (State M n) = Some a.
Proof.
  intros * Owner Fresh Input Good Src.
  destruct (recorded_peak _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src)
    as (b & p & o & Plan & Exit & Cut & Sharp).
  exists p,o. split;[assumption|]. split;[assumption|]. intros j.
  rewrite (cutoff_result _ _ _ _ Cut j o),<- (Sharp j). tauto.
Qed.

Theorem recorded_profile : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  raw_row_source E f env i es d (State M n) = Some (Returned t r) ->
  forall pick, exists plan, valid_positions (length (entry_roles E (kernel E) f env es)) plan /\
    forall j, adaptive_call E f env i es pick j (State M n) =
      adaptive_call E f env i es (scripted plan) j (State M n).
Proof.
  intros * Owner Fresh Input Good Src pick.
  pose proof (body_site_clean id f i es Owner (recorded_member _ _ _ _ _ _ Input)) as Clean.
  pose proof (arguments_valid E (scope_of f) env es Good Clean) as Valid.
  destruct (proj1 (recorded_adaptive _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src pick)) as (h & o & Step).
  destruct (profile_script E _ (kernel E i)
    (NativeCxxOrderBridge.started (entry_roles E (kernel E) f env es) (State M n)) Valid pick h o Step)
    as (plan & Hit & Same).
  exists plan. split;[now apply ballot_membership|]. intros j. exact (Same j (kernel E i)).
Qed.
