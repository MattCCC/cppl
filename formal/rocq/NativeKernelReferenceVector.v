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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Section Vector.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.
Variables (d : nat) (s : state).

Definition ref_result (a : param * operand) v :=
  exists r, act (snd a) d s = Some (Returned s r) /\
    act (check_ref N layout E sc (fst a) r) d s = Some (Returned s v).

Definition ref_error (a : param * operand) :=
  act (snd a) d s = Some Undefined \/
  exists r, act (snd a) d s = Some (Returned s r) /\
    act (check_ref N layout E sc (fst a) r) d s = Some Undefined.

Definition binding_value p v :=
  exists ty q, resolved N sc (par_type p) = Some ty /\ v = RLoc q.

Definition ref_vector xs := task_vector d s (pending_parameters N layout E sc xs).

Theorem ref_result_place : forall a v, ref_result a v -> binding_value (fst a) v.
Proof.
  intros * (r & Run & Bound).
  destruct (check_location N layout E sc (fst a) r d s) as [Bad|(ty & q & Resolved & Check)].
  - congruence.
  - exists ty,q. split;[assumption|congruence].
Qed.

Theorem ref_action_ok : forall a, inspection d s (snd a) -> forall v,
  inspect_task d s (reference_task N layout E sc a) = Some v <-> ref_result a v.
Proof.
  intros * Good v.
  rewrite (inspect_task_ok _ _ _ (proj2 (task_inspection N layout E sc d s a) Good)).
  change (chain (act (snd a)) (fun r => act (check_ref N layout E sc (fst a) r)) d s =
    Some (Returned s v) <-> ref_result a v).
  unfold chain. split.
  - destruct Good as [[r Run]|Bad];[rewrite Run|now rewrite Bad].
    intros Bound. exists r. exact (conj Run Bound).
  - intros (r & Run & Bound). rewrite Run. exact Bound.
Qed.

Theorem ref_action_bad : forall a, inspection d s (snd a) ->
  inspect_task d s (reference_task N layout E sc a) = None <-> ref_error a.
Proof.
  intros * Good.
  rewrite (inspect_task_bad _ _ _ (proj2 (task_inspection N layout E sc d s a) Good)).
  change (chain (act (snd a)) (fun r => act (check_ref N layout E sc (fst a) r)) d s =
    Some Undefined <-> ref_error a).
  unfold chain. split.
  - destruct Good as [[r Run]|Bad].
    + rewrite Run. intros Bound. right. exists r. exact (conj Run Bound).
    + intro. now left.
  - intros [Bad|(r & Run & Bound)];[now rewrite Bad|rewrite Run;exact Bound].
Qed.

Theorem ref_error_no_result : forall a, ref_error a -> forall v, ~ ref_result a v.
Proof.
  intros * [Bad|(r & Run & Bad)] v (x & Step & End);[congruence|].
  rewrite Run in Step. injection Step as <-. rewrite Bad in End. discriminate.
Qed.

Theorem ref_vector_spec : forall xs, Forall (ref_operand d s) xs ->
  forall vs, ref_vector xs = Some vs <-> Forall2 ref_result xs vs.
Proof.
  intros * Good vs. unfold ref_vector. rewrite task_vector_spec.
  revert vs. induction Good as [|a xs Here Rest IH];intros vs.
  - split;intro R;inversion R;constructor.
  - split;intro R;inversion R as [|? v ? rs First Tail];subst;constructor.
    + exact (proj1 (ref_action_ok a (proj1 (proj2 Here)) v) First).
    + exact (proj1 (IH _) Tail).
    + exact (proj2 (ref_action_ok a (proj1 (proj2 Here)) v) First).
    + exact (proj2 (IH _) Tail).
Qed.

Theorem ref_vector_bindings : forall xs, Forall (ref_operand d s) xs ->
  forall vs, ref_vector xs = Some vs -> Forall2 binding_value (map fst xs) vs.
Proof.
  intros * Good vs Vec. apply (proj1 (ref_vector_spec _ Good _)) in Vec. clear Good.
  induction Vec;constructor;[now apply ref_result_place|assumption].
Qed.

Theorem ref_vector_error : forall xs, Forall (ref_operand d s) xs ->
  (ref_vector xs = None <-> exists a, In a xs /\ ref_error a).
Proof.
  intros * Good. unfold ref_vector. rewrite task_vector_failure. rewrite Forall_forall in Good.
  split.
  - intros (u & Member & Bad). apply in_map_iff in Member as (a & <- & Inside).
    exists a. split;[assumption|]. now apply (proj1 (ref_action_bad _ (proj1 (proj2 (Good _ Inside))))).
  - intros (a & Inside & Bad). exists (reference_task N layout E sc a).
    split;[exact (in_map _ _ _ Inside)|]. now apply (proj2 (ref_action_bad _ (proj1 (proj2 (Good _ Inside))))).
Qed.

Theorem ref_vector_length : forall xs vs, ref_vector xs = Some vs -> length xs = length vs.
Proof.
  intros * Run. pose proof (task_vector_length _ _ _ _ Run) as Size.
  unfold pending_parameters in Size. now rewrite length_map in Size.
Qed.
End Vector.
