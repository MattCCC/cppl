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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Local Opaque resolved.

Section Live.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.
Variables (d : nat) (s : state).

Theorem result_plan : forall xs vs,
  Forall2 (ref_result N layout E sc d s) xs vs -> Forall (ref_operand d s) xs ->
  exists plan, reference_plan N sc (map fst xs) vs = Some plan /\ live_plan s plan /\
    forall env, ref_environment N sc (map fst xs) vs env = Some (activate plan env).
Proof.
  intros * Values. induction Values as [|a v xs vs Here Tail IH];intro Good.
  - exists []. split;[reflexivity|split;[constructor|reflexivity]].
  - apply Forall_cons_iff in Good as [[Ref _] Rest].
    destruct (IH Rest) as (plan & Plan & Live & Install).
    destruct (proj1 (ref_result_iff N layout E sc d s a v) Here)
      as (r & q & Hit & -> & ty & Resolved & Place & Binds).
    exists ((par_name (fst a),(ty,q))::plan).
    split.
    + cbn [map reference_plan direct_place]. rewrite Ref,Resolved,Plan. reflexivity.
    + split.
      * constructor;[exact Binds|exact Live].
      * intros env. cbn [map ref_environment activate]. rewrite Resolved. apply Install.
Qed.

Theorem successful_plan : forall xs, Forall (ref_operand d s) xs ->
  forall vs, ref_vector N layout E sc d s xs = Some vs ->
  exists plan, reference_plan N sc (map fst xs) vs = Some plan /\ live_plan s plan /\
    forall env, staged_entry N layout E sc d s xs env = Some (activate plan env).
Proof.
  intros * Good vs Vec.
  destruct (result_plan _ _ (proj1 (ref_vector_spec N layout E sc d s xs Good vs) Vec) Good)
    as (plan & Plan & Live & Install).
  exists plan. split;[assumption|]. split;[assumption|].
  intros env. unfold staged_entry. rewrite Vec. apply Install.
Qed.

Theorem entry_plan : forall xs, Forall (ref_operand d s) xs ->
  forall env active, staged_entry N layout E sc d s xs env = Some active ->
  exists vs plan, ref_vector N layout E sc d s xs = Some vs /\
    reference_plan N sc (map fst xs) vs = Some plan /\ live_plan s plan /\ activate plan env = active.
Proof.
  intros * Good env active Entry.
  destruct (entry_vector _ _ _ _ _ _ _ _ _ Entry) as (vs & Vec & _).
  destruct (successful_plan _ Good _ Vec) as (plan & Plan & Live & Install).
  exists vs,plan. split;[assumption|]. split;[assumption|]. split;[assumption|].
  specialize (Install env). rewrite Entry in Install. now injection Install.
Qed.

Theorem entry_rebinding : forall xs, Forall (ref_operand d s) xs ->
  forall env active, staged_entry N layout E sc d s xs env = Some active ->
  exists plan, live_plan s plan /\ activate plan env = active /\
    forall t, extends (memory s) (memory t) -> forall E' layout' k j,
      bind_named E' layout' plan env k j t = k active j t.
Proof.
  intros * Good env active Entry.
  destruct (entry_plan _ Good _ _ Entry) as (vs & plan & _ & _ & Live & <-).
  exists plan. split;[assumption|]. split;[reflexivity|].
  intros t Extended. exact (fun E' layout' => activate_live _ _ (live_later _ _ _ Extended Live) E' layout' env).
Qed.

Theorem entry_caller_independent : forall xs, Forall (ref_operand d s) xs ->
  forall env active, staged_entry N layout E sc d s xs env = Some active ->
  exists plan, live_plan s plan /\ forall env' pick k,
    staged_refs N layout E sc pick xs env' k d s = k (activate plan env') d s.
Proof.
  intros * Good env active Entry.
  destruct (entry_vector _ _ _ _ _ _ _ _ _ Entry) as (vs & Vec & _).
  destruct (successful_plan _ Good _ Vec) as (plan & Plan & Live & Install).
  exists plan. split;[assumption|]. intros env' pick k.
  rewrite (preflight_run _ _ _ _ _ _ _ Good),Install. reflexivity.
Qed.

Theorem staged_rebinding : forall xs, Forall (ref_operand d s) xs ->
  forall env active, staged_entry N layout E sc d s xs env = Some active ->
  exists plan, live_plan s plan /\ forall pick k,
    staged_refs N layout E sc pick xs env k d s = bind_named E layout plan env k d s.
Proof.
  intros * Good env active Entry.
  destruct (entry_caller_independent _ Good env active Entry) as (plan & Live & Eq).
  exists plan. split;[assumption|]. intros pick k. now rewrite Eq,(activate_live _ _ Live).
Qed.

Theorem entry_retains_references : forall xs, Forall (ref_operand d s) xs ->
  forall env active, staged_entry N layout E sc d s xs env = Some active ->
  exists plan, activate plan env = active /\
    forall v, below (next s) (memory s) -> live_plan (extended s v) plan.
Proof.
  intros * Good env active Entry.
  destruct (entry_plan _ Good _ _ Entry) as (vs & plan & _ & _ & Live & Eq).
  exists plan. split;[assumption|]. intros v Fresh. exact (live_slot _ _ _ Fresh Live).
Qed.
End Live.
