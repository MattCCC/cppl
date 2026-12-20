From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelNamedSites NativeKernelMemberOperands.
From CppL Require Import NativeKernelParameterTasks NativeKernelSerialTasks NativeKernelTaskEvaluation NativeKernelMemberSites.
From CppL Require Import NativeKernelReferenceTasks.
From CppL Require Import NativeKernelTaskSlots NativeKernelTaskSchedule NativeKernelTaskRoutes NativeKernelTaskCardinality NativeKernelStagedCall.
From CppL Require Import NativeKernelFieldScheduleCounts NativeKernelTaskDispatch NativeKernelTaskReplay NativeKernelTaskRealization NativeKernelOrderBallots NativeKernelScriptedOrder.
From CppL Require Import NativeKernelTaskVector.
From CppL Require Import NativeKernelReferenceVector NativeKernelDirectDepths.
From CppL Require Import NativeKernelVectorActivation.
From CppL Require Import NativeKernelVectorPlaces NativeKernelReferenceActivation NativeKernelTaskPreflight NativeKernelFieldTaskTrace NativeKernelDelayedSchedules.
From CppL Require Import NativeKernelTaskLivePlan NativeKernelReferenceGather NativeKernelReferenceAdmission NativeKernelReferenceEntry NativeKernelExpressionAdmission NativeKernelFixedAdmission NativeKernelFieldPreflight.
From CppL Require Import NativeKernelTaskAdmission NativeKernelTaskGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Local Opaque ordinary_expression kernel_function actual_body guard_exit.

Section Paths.
Variable i : positive.
Variable es : list expr.
Variable env : environment.
Hypothesis site_ok : In (i,es) field_sites.
Hypothesis named : forallb (path_name (object_name env)) es = true.

Theorem task_target : exists f body ty,
  kernel_function i = Some f /\ length (fn_params f) = length es /\
  forall E sc d s, applicable E sc env i f body ty es d s.
Proof.
  assert (Test : field_site (i,es) = true).
  { revert site_ok. unfold field_sites. generalize direct_calls. intros sites Inside.
    apply filter_In in Inside. exact (proj2 Inside). }
  destruct (field_applicable _ _ _ Test named) as (f & body & ty & Ready).
  pose proof (Ready plain_platform (scope_of f) 0 (State [] 0)) as H.
  destruct H as [Def Body Ty _ Size _ _ _].
  exists f,body,ty. split;[assumption|]. split;[|assumption].
  exact (eq_trans Size (proj1 (checked_paths plain_platform (scope_of f) env es named))).
Qed.

Theorem task_target_ready : forall f, kernel_function i = Some f ->
  length (fn_params f) = length es /\
  forall E sc d s, Forall (ref_operand d s) (input_tasks E sc env f es).
Proof.
  intros * Def. destruct task_target as (g & b & ty & Other & Size & Ready).
  rewrite Def in Other. injection Other as <-. split;[assumption|].
  intros E sc d s. exact (direct_reads _ _ _ _ _ _ _ _ _ _ (Ready E sc d s)).
Qed.

Theorem field_admission : forall f, kernel_function i = Some f ->
  forall E sc d s, admitted_plan kernel_names (scope_of f) (input_tasks E sc env f es) d s =
    preflight env i es s.
Proof.
  intros * Def E sc d s. unfold preflight. rewrite Def.
  exact (fixed_plan env f es (proj1 (task_target_ready _ Def)) named E sc d s).
Qed.

Theorem preflight_task_entry : forall f, kernel_function i = Some f ->
  forall E sc d s, task_entry E sc env f es d s =
    option_map (fun plan => activate plan []) (preflight env i es s).
Proof.
  intros * Def E sc d s. unfold task_entry.
  rewrite (admission_agreement _ _ _ _ _ _ _ (proj2 (task_target_ready _ Def) E sc (S d) s)).
  now rewrite (field_admission _ Def).
Qed.

Theorem preflight_task_fault : forall f, kernel_function i = Some f ->
  forall E sc d s, preflight env i es s = None <->
    exists a, In a (input_tasks E sc env f es) /\
      ref_error kernel_names kernel_layout E (scope_of f) d s a.
Proof.
  intros * Def E sc d s.
  pose proof (proj2 (task_target_ready _ Def) E sc d s) as Good.
  rewrite <- (field_admission _ Def E sc d),<- (vector_absent kernel_names kernel_layout E _ _ _ _ Good).
  exact (ref_vector_error _ _ _ _ _ _ _ Good).
Qed.

Theorem field_task_arity : forall f, kernel_function i = Some f ->
  forall E sc, length (input_tasks E sc env f es) = length es.
Proof.
  intros * Def E sc. unfold input_tasks.
  rewrite length_combine,(proj1 (task_target_ready _ Def)),(proj1 (checked_paths E sc env es named)).
  apply Nat.min_id.
Qed.

Theorem preflight_task_traces : forall f, kernel_function i = Some f ->
  forall s plan, preflight env i es s = Some plan ->
  forall E sc d route, In route (ref_plans (length es)) <->
    exists pick, field_attempts E sc env f es pick d s = route.
Proof.
  intros * Def s plan Check E sc d route.
  pose proof (proj2 (task_target_ready _ Def) E sc d s) as Good.
  rewrite <- (field_admission _ Def E sc d) in Check.
  pose proof (admission_task_routes kernel_names kernel_layout E (scope_of f) d s _
    Good plan Check route) as Exact.
  rewrite (field_task_arity _ Def) in Exact. exact Exact.
Qed.

Theorem preflight_task_entry_stable : forall f, kernel_function i = Some f ->
  forall E F sc tc d j s, task_entry E sc env f es d s = task_entry F tc env f es j s.
Proof. intros * Def E F sc tc d j s. now rewrite !(preflight_task_entry _ Def). Qed.

Theorem preflight_task_execution : exists f body ty,
  kernel_function i = Some f /\ fn_body f = Some body /\
  kind_of kernel_names (scope_of f) (fn_return f) = Some ty /\
  forall E sc pick j s, staged_local E sc env pick i es (S j) s =
    match preflight env i es s with
    | None => Some Undefined
    | Some plan => guard_exit (fn_noexcept f) (actual_body E f body ty j plan) (S j) s
    end.
Proof.
  destruct (field_entry i es env site_ok named) as (f & b & ty & Def & Body & Kind & Eq).
  exists f,b,ty. split;[assumption|]. split;[assumption|]. split;[assumption|].
  intros E sc pick j s.
  rewrite (field_stage_agreement _ _ site_ok env named E sc pick left_to_right).
  exact (Eq E sc left_to_right j s).
Qed.

Theorem preflight_refusal : forall s, preflight env i es s = None ->
  forall E sc pick j, staged_local E sc env pick i es (S j) s = Some Undefined.
Proof.
  intros * Missing E sc pick j.
  destruct preflight_task_execution as (f & b & ty & _ & _ & _ & Eq).
  now rewrite Eq,Missing.
Qed.

End Paths.
