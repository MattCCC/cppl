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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Local Opaque resolved.

Section Preflight.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.
Variables (d : nat) (s : state) (xs : list (param * operand)).
Hypothesis Good : Forall (ref_operand d s) xs.

Definition staged_entry env :=
  match ref_vector N layout E sc d s xs with
  | None => None
  | Some vs => ref_environment N sc (map fst xs) vs env
  end.

Theorem entry_vector : forall env active, staged_entry env = Some active ->
  exists vs, ref_vector N layout E sc d s xs = Some vs /\
    ref_environment N sc (map fst xs) vs env = Some active.
Proof.
  intros * Step. unfold staged_entry in Step.
  destruct (ref_vector N layout E sc d s xs) as [vs|] eqn:Vector;[|discriminate].
  exists vs. split;[reflexivity|exact Step].
Qed.

Theorem entry_ready : forall env, (exists active, staged_entry env = Some active) <->
  exists vs, ref_vector N layout E sc d s xs = Some vs.
Proof.
  intros. split.
  - intros [active Step]. destruct (entry_vector _ _ Step) as (vs & Vector & _). now exists vs.
  - intros [vs Vector]. unfold staged_entry. rewrite Vector.
    apply activation_iff. exact (ref_vector_bindings N layout E sc d s xs Good vs Vector).
Qed.

Theorem entry_failure : forall env, staged_entry env = None <->
  exists a, In a xs /\ ref_error N layout E sc d s a.
Proof.
  intros env. rewrite <- (ref_vector_error N layout E sc d s xs Good).
  split.
  - intro Missing. destruct (ref_vector N layout E sc d s xs) as [vs|] eqn:Vec;[|reflexivity].
    destruct (proj2 (entry_ready env) (ex_intro _ vs Vec)) as [active Hit]. congruence.
  - intros Missing. unfold staged_entry. now rewrite Missing.
Qed.

Theorem entry_depths : forall env active, valid_environment E env ->
  staged_entry env = Some active -> valid_environment E active.
Proof.
  intros * Valid Step. destruct (entry_vector _ _ Step) as (vs & _ & Run).
  exact (activation_depths _ _ _ _ _ _ _ Valid Run).
Qed.

Theorem entry_extension : forall env active, staged_entry env = Some active ->
  exists locals, active = locals ++ env /\ length locals = length xs /\
    Forall (fun pair => exists ty q, snd pair = BRef ty q) locals.
Proof.
  intros * Step. destruct (entry_vector _ _ Step) as (vs & _ & Run).
  destruct (activation_extension _ _ _ _ _ _ Run) as (locals & Eq & Size & Names).
  exists locals. rewrite length_map in Size. exact (conj Eq (conj Size Names)).
Qed.

Theorem entry_names : forall env active, staged_entry env = Some active ->
  map fst active = rev (map (fun a => par_name (fst a)) xs) ++ map fst env.
Proof.
  intros * Step. destruct (entry_vector _ _ Step) as (vs & _ & Run).
  rewrite (activation_names _ _ _ _ _ _ Run),map_map. reflexivity.
Qed.

Theorem preflight_run : forall pick env k,
  staged_refs N layout E sc pick xs env k d s =
    match staged_entry env with Some active => k active d s | None => Some Undefined end.
Proof.
  intros. unfold staged_refs.
  rewrite (vector_staged _ _ _ _ (parameter_inspections N layout E sc _ _ _ Good)).
  unfold staged_entry,ref_vector,install_after.
  destruct (task_vector d s (pending_parameters N layout E sc xs)) as [vs|];[|reflexivity].
  rewrite activation_exact. now destruct (ref_environment N sc (map fst xs) vs env).
Qed.

Theorem preflight_reject : forall env a, In a xs -> ref_error N layout E sc d s a ->
  forall pick k, staged_refs N layout E sc pick xs env k d s = Some Undefined.
Proof.
  intros * Member Bad pick k.
  rewrite preflight_run,(proj2 (entry_failure env) (ex_intro _ a (conj Member Bad))). reflexivity.
Qed.

Theorem preflight_no_entry : forall env, staged_entry env = None <->
  forall pick k, staged_refs N layout E sc pick xs env k d s = Some Undefined.
Proof.
  intros env. split.
  - intros Bad pick k. now rewrite preflight_run,Bad.
  - intros All. specialize (All (replay_tasks []) (fun _ => diverge)).
    rewrite preflight_run in All. destruct (staged_entry env);[discriminate|reflexivity].
Qed.

Theorem preflight_routes : forall env active, staged_entry env = Some active ->
  forall plan, In plan (ref_plans (length xs)) <->
  exists pick, issue_log pick (pending_parameters N layout E sc xs) d s = plan.
Proof.
  intros * Step plan. destruct (entry_vector _ _ Step) as (vs & Values & _).
  unfold ref_plans. rewrite <- (ref_shape_actual N layout E sc xs).
  exact (vector_realization _ _ _ _ (parameter_inspections N layout E sc _ _ _ Good) Values plan).
Qed.
End Preflight.
