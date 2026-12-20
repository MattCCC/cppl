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
From CppL Require Import NativeKernelPairedSchedules NativeKernelStagedFieldSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Local Opaque kernel_function field_sites preflight.

Theorem field_sizes : forall i es, In (i,es) field_sites -> length es = 2 \/ length es = 3.
Proof.
  intros * Member.
  assert (All : forallb (fun n => (n =? 2) || (n =? 3)) field_arities = true).
  { vm_compute. reflexivity. }
  assert (Inside : In (length es) field_arities).
  { exact (in_map (fun p : site => length (snd p)) field_sites (i,es) Member). }
  revert All Inside. generalize field_arities. intros arities All Inside.
  rewrite forallb_forall in All. specialize (All _ Inside).
  now rewrite orb_true_iff,!Nat.eqb_eq in All.
Qed.

Theorem field_population : forall i es, In (i,es) field_sites ->
  (length (immediate_plans (length es)),length (delayed_plans (length es))) =
  match length es with 2 => (2,4) | _ => (6,84) end.
Proof.
  intros * Member. pose proof (delayed_count (length es)) as Count.
  rewrite immediate_count. destruct (field_sizes _ _ Member) as [Size|Size];
    rewrite Size in Count |- *; vm_compute in Count; cbn [fact]; f_equal; lia.
Qed.

Section FieldSite.
Variable i : positive.
Variable es : list expr.
Variable env : environment.
Variable f : func.
Variable s : state.
Hypothesis site_ok : In (i,es) field_sites.
Hypothesis named : forallb (path_name (object_name env)) es = true.
Hypothesis Def : kernel_function i = Some f.
Hypothesis Good : preflight env i es s <> None.

Definition attainable E sc d route :=
  exists pick, field_attempts E sc env f es pick d s = route.

Theorem attainable_iff : forall E sc d route,
  attainable E sc d route <-> In route (ref_plans (length es)).
Proof.
  intros. symmetry. destruct (preflight env i es s) as [plan|] eqn:Step.
  - exact (preflight_task_traces _ _ _ site_ok named _ Def _ _ Step E sc d route).
  - contradiction.
Qed.

Theorem attainable_stable : forall E F sc tc d j route,
  attainable E sc d route <-> attainable F tc j route.
Proof. intros. now rewrite !attainable_iff. Qed.

Theorem attempted_size : forall E sc d pick,
  length (field_attempts E sc env f es pick d s) = 2 * length es.
Proof.
  intros. apply ref_plan_length. apply (proj1 (attainable_iff E sc d _)).
  now exists pick.
Qed.

Theorem field_issue_replay : forall E sc d plan, In plan (ref_plans (length es)) ->
  field_attempts E sc env f es (replay_tasks plan) d s = plan.
Proof.
  intros * Member.
  assert (Legal : In plan (schedules (slots (field_tasks E sc env f es)))).
  { unfold field_tasks. rewrite ref_shape_actual.
    change (In plan (ref_plans (length (input_tasks E sc env f es)))).
    now rewrite (field_task_arity _ _ _ site_ok named _ Def). }
  destruct (issued_plan _ _ Legal d s) as (extra & Eq).
  change (plan = field_attempts E sc env f es (replay_tasks plan) d s ++ extra) in Eq.
  pose proof (f_equal (@length nat) Eq) as Size.
  rewrite length_app,attempted_size,(ref_plan_length _ _ Member) in Size.
  assert (Empty : length extra = 0) by lia.
  apply length_zero_iff_nil in Empty. now rewrite Empty,app_nil_r in Eq.
Qed.

Theorem field_replay_exact : forall E sc d route,
  attainable E sc d route <->
  field_attempts E sc env f es (replay_tasks route) d s = route.
Proof.
  intros. split.
  - rewrite attainable_iff. apply field_issue_replay.
  - intros Hit. now exists (replay_tasks route).
Qed.

Theorem immediate_attainable : forall E sc d route,
  In route (immediate_plans (length es)) <->
  attainable E sc d route /\ exists steps, route = consecutive steps.
Proof. intros. rewrite attainable_iff. apply immediate_characterization. Qed.

Theorem delayed_attainable : forall E sc d route,
  In route (delayed_plans (length es)) <->
  attainable E sc d route /\ ~ exists steps, route = consecutive steps.
Proof.
  intros. rewrite attainable_iff,delayed_characterization,immediate_characterization.
  tauto.
Qed.

Theorem delayed_field_witness : forall E sc d, exists pick,
  ~ exists steps, field_attempts E sc env f es pick d s = consecutive steps.
Proof.
  intros. assert (Lower : 2 <= length es) by (destruct (field_sizes _ _ site_ok);lia).
  destruct (delayed_nonempty _ Lower) as (route & Hit).
  rewrite (delayed_attainable E sc d) in Hit.
  destruct Hit as [[pick Eq] Delay]. exists pick. now rewrite Eq.
Qed.

End FieldSite.
