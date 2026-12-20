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
From CppL Require Import NativeKernelDirectCutoff.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma guarded_return : forall m flag d s t v,
  guard_exit flag m d s = Some (Returned t v) -> m d s = Some (Returned t v).
Proof.
  intros m [] d s t v;[|trivial].
  unfold guard_exit,quiet. destruct (m d s) as [[u x|u e| |]|];congruence.
Qed.

Definition field_tasks E sc env f es :=
  pending_parameters kernel_names kernel_layout E (scope_of f)
    (combine (fn_params f) (actual_operands E sc env es)).

Definition field_attempts E sc env f es pick d s :=
  issue_log pick (field_tasks E sc env f es) d s.

Section Field.
Variables (E : platform) (sc : scope) (env : environment) (i : BinNums.positive)
  (f : func) (stmt : stmt) (ty : result_kind) (es : list expr) (d : nat) (s : state).
Hypothesis Ready : applicable E sc env i f stmt ty es (S d) s.
Hypothesis Paths : forallb (path_name (object_name env)) es = true.

Theorem task_signature : slots (field_tasks E sc env f es) = ref_shape (length es).
Proof.
  unfold field_tasks. rewrite (field_slots _ _ _ _ _ _ _ _ _ _ Ready).
  rewrite (full_arguments _ _ _ _ _ _ _ _ _ _ Ready),(proj1 (checked_paths E sc env es Paths)).
  reflexivity.
Qed.

Theorem field_remaining : total (field_tasks E sc env f es) = 2 * length es.
Proof. rewrite <- amount_slots,task_signature. apply ref_actions. Qed.

Theorem field_attempted_prefix : forall pick, exists suffix,
  In (field_attempts E sc env f es pick (S d) s ++ suffix) (ref_plans (length es)).
Proof.
  intros. unfold field_attempts,ref_plans. rewrite <- task_signature. apply issue_prefix.
Qed.

Theorem field_script_prefix : forall plan, In plan (ref_plans (length es)) ->
  exists suffix, plan = field_attempts E sc env f es (replay_tasks plan) (S d) s ++ suffix.
Proof.
  intros * Member. unfold ref_plans in Member. rewrite <- task_signature in Member.
  exact (issued_plan _ _ Member (S d) s).
Qed.

Definition after_checks :=
  install_after kernel_names (scope_of f)
    (combine (fn_params f) (actual_operands E sc env es)) []
    (continue_body kernel_names kernel_global kernel_layout E kernel_tables
       (kernel_at E d) (scope_of f) ty stmt).

Theorem field_serial_return : forall t v,
  ordinary_expression E sc env i es (S d) s = Some (Returned t v) ->
  serial (field_tasks E sc env f es) after_checks (S d) s = Some (Returned t v).
Proof.
  intros * Run. rewrite <- (staged_expression_exact _ _ _ (replay_tasks []) _ _ _ _ _ _ _ Ready) in Run.
  pose proof (guarded_return _ _ _ _ _ _ Run) as Unguarded.
  change (staged rv (replay_tasks []) (field_tasks E sc env f es) after_checks (S d) s =
    Some (Returned t v)) in Unguarded.
  unfold field_tasks in Unguarded.
  rewrite (staged_exact _ _ _ _ _ (parameter_inspections kernel_names kernel_layout E (scope_of f)
    _ _ _ (direct_reads _ _ _ _ _ _ _ _ _ _ Ready))) in Unguarded. exact Unguarded.
Qed.

Theorem field_schedule_realized : forall t v,
  ordinary_expression E sc env i es (S d) s = Some (Returned t v) ->
  forall plan, In plan (ref_plans (length es)) ->
    field_attempts E sc env f es (replay_tasks plan) (S d) s = plan /\
    staged_expression E sc env (replay_tasks plan) i f stmt ty es (S d) s = Some (Returned t v).
Proof.
  intros * Run plan Member. unfold ref_plans in Member. rewrite <- task_signature in Member.
  split.
  - exact (proj1 (all_routes_success _ _ _ _ _ _ _
      (parameter_inspections kernel_names kernel_layout E (scope_of f) _ _ _
        (direct_reads _ _ _ _ _ _ _ _ _ _ Ready))
      (field_serial_return _ _ Run) plan Member)).
  - rewrite (staged_expression_exact _ _ _ _ _ _ _ _ _ _ _ Ready). exact Run.
Qed.

Theorem field_all_attempts : forall t v,
  ordinary_expression E sc env i es (S d) s = Some (Returned t v) ->
  forall plan, In plan (ref_plans (length es)) <->
    exists pick, field_attempts E sc env f es pick (S d) s = plan.
Proof.
  intros * Run plan. unfold ref_plans. rewrite <- task_signature.
  exact (successful_routes_exact _ _ _ _ _ _ _
    (parameter_inspections kernel_names kernel_layout E (scope_of f) _ _ _
      (direct_reads _ _ _ _ _ _ _ _ _ _ Ready)) (field_serial_return _ _ Run) plan).
Qed.
End Field.
