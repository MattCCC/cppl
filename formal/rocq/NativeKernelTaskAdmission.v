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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Local Opaque resolved.

Section Admission.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.
Variables (d : nat) (s : state).

(* The input vector may contain xvalues. Replace each successful
   argument with its checked location before comparing the plans. *)
Theorem checked_inputs : forall xs vs, Forall2 (ref_result N layout E sc d s) xs vs ->
  exists rs, gather d s (map snd xs) = Some rs /\
    Forall2 (fun r v => direct_place r = direct_place v) rs vs.
Proof.
  intros * Both. induction Both as [|a v xs vs Here Tail IH].
  - exists []. split;[reflexivity|constructor].
  - destruct IH as (rs & Reads & Places).
    destruct (proj1 (ref_result_iff N layout E sc d s a v) Here)
      as (r & q & Hit & -> & ty & Ty & Place & Live).
    exists (r::rs). split.
    + cbn [map gather]. rewrite Hit,Reads. reflexivity.
    + constructor;[exact Place|assumption].
Qed.

Lemma same_locations : forall rs vs, Forall2 (fun r v => direct_place r = direct_place v) rs vs ->
  forall ps, reference_plan N sc ps rs = reference_plan N sc ps vs.
Proof.
  intros * Both. induction Both as [|r v rs vs Eq _ IH];intros [|p ps];try reflexivity.
  cbn [reference_plan]. now rewrite Eq,IH.
Qed.

Theorem vector_admitted : forall xs, Forall (ref_operand d s) xs ->
  forall vs, ref_vector N layout E sc d s xs = Some vs ->
  exists plan, admitted_plan N sc xs d s = Some plan /\ live_plan s plan /\
    reference_plan N sc (map fst xs) vs = Some plan /\
    forall env, staged_entry N layout E sc d s xs env = Some (activate plan env).
Proof.
  intros * Good vs Vec.
  destruct (checked_inputs _ _ (proj1 (ref_vector_spec N layout E sc d s xs Good vs) Vec))
    as (rs & Reads & Places).
  destruct (successful_plan N layout E sc d s xs Good vs Vec) as (plan & Plan & Live & Install).
  exists plan. split;[|exact (conj Live (conj Plan Install))].
  apply admission_exact. exists rs. split;[assumption|].
  rewrite (same_locations rs vs Places). now split.
Qed.

Theorem admission_agreement : forall xs, Forall (ref_operand d s) xs ->
  forall env, staged_entry N layout E sc d s xs env =
    option_map (fun plan => activate plan env) (admitted_plan N sc xs d s).
Proof.
  intros * Good env.
  destruct (ref_vector N layout E sc d s xs) as [vs|] eqn:Vec.
  - destruct (vector_admitted _ Good _ Vec) as (p & Hit & _ & _ & Install).
    rewrite Hit. exact (Install env).
  - assert (No : staged_entry N layout E sc d s xs env = None).
    { unfold staged_entry. now rewrite Vec. }
    rewrite No.
    pose proof (staged_immediate N layout E sc d s xs Good (replay_tasks []) left_to_right env
      (fun _ => diverge)) as Eq.
    rewrite (preflight_run _ _ _ _ _ _ _ Good),No,
      (reference_entry N sc xs layout E d s Good) in Eq.
    destruct (admitted_plan N sc xs d s);[discriminate|reflexivity].
Qed.

Theorem vector_absent : forall xs, Forall (ref_operand d s) xs ->
  (ref_vector N layout E sc d s xs = None <-> admitted_plan N sc xs d s = None).
Proof.
  intros * Good. rewrite (ref_vector_error _ _ _ _ _ _ _ Good).
  rewrite <- (entry_failure N layout E sc d s xs Good []),(admission_agreement _ Good).
  destruct (admitted_plan N sc xs d s);cbn [option_map];split;intros H;[discriminate|discriminate|reflexivity|reflexivity].
Qed.

Theorem admission_task_routes : forall xs, Forall (ref_operand d s) xs ->
  forall plan, admitted_plan N sc xs d s = Some plan ->
  forall route, In route (ref_plans (length xs)) <->
    exists pick, issue_log pick (pending_parameters N layout E sc xs) d s = route.
Proof.
  intros * Good plan Hit.
  assert (Entry : staged_entry N layout E sc d s xs [] = Some (activate plan [])).
  { now rewrite (admission_agreement _ Good),Hit. }
  exact (preflight_routes N layout E sc d s xs Good _ _ Entry).
Qed.

Theorem admission_task_run : forall xs, Forall (ref_operand d s) xs ->
  forall pick env k,
    staged_refs N layout E sc pick xs env k d s =
    match admitted_plan N sc xs d s with
    | None => Some Undefined
    | Some plan => k (activate plan env) d s
    end.
Proof.
  intros * Good pick env k. rewrite (preflight_run _ _ _ _ _ _ _ Good),
    (admission_agreement _ Good). now destruct (admitted_plan N sc xs d s).
Qed.
End Admission.
