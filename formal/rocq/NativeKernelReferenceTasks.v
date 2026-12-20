From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelNamedSites NativeKernelMemberOperands.
From CppL Require Import NativeKernelParameterTasks NativeKernelSerialTasks NativeKernelTaskEvaluation NativeKernelMemberSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Section Checks.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.

Definition reference_task (a : param * operand) :=
  Task (snd a) [check_ref N layout E sc (fst a)].
Definition pending_parameters := map reference_task.
Definition staged_refs pick xs env k :=
  staged rv pick (pending_parameters xs) (install_after N sc xs env k).

Theorem parameters_packed : forall xs,
  map packed (pending_parameters xs) = combined_operands N layout E sc xs.
Proof.
  intros. unfold pending_parameters. rewrite map_map. reflexivity.
Qed.

Theorem parameters_work : forall xs, total (pending_parameters xs) = 2 * length xs.
Proof.
  induction xs as [|a xs IH];[reflexivity|].
  change (2 + total (pending_parameters xs) = 2 * S (length xs)). lia.
Qed.

Theorem task_inspection : forall d s a,
  reads_only d s (reference_task a) <-> inspection d s (snd a).
Proof.
  intros. unfold reference_task. rewrite compound_stage. split;[tauto|].
  intros Here. split;[assumption|]. intros r Hit.
  apply single_stage. apply check_inspection.
Qed.

Theorem parameter_inspections : forall d s xs, Forall (ref_operand d s) xs ->
  Forall (reads_only d s) (pending_parameters xs).
Proof.
  intros * Good. induction Good;constructor;[|assumption].
  apply task_inspection. exact (proj1 (proj2 H)).
Qed.

Theorem staged_packed : forall d s xs, Forall (ref_operand d s) xs ->
  forall pick k, staged rv pick (pending_parameters xs) k d s =
    in_turn false (combined_operands N layout E sc xs) k d s.
Proof.
  intros * Good pick k.
  rewrite (staged_exact _ _ _ _ _ (parameter_inspections _ _ _ Good) k).
  unfold serial. now rewrite parameters_packed.
Qed.

Theorem staged_references : forall d s xs, Forall (ref_operand d s) xs ->
  forall pick env k,
    staged_refs pick xs env k d s = bind_after N layout E sc xs env k d s.
Proof.
  intros * Good pick env k. unfold staged_refs.
  rewrite (staged_packed _ _ _ Good).
  exact (interleaved_source _ _ _ _ _ _ _ Good env k).
Qed.

Theorem staged_immediate : forall d s xs, Forall (ref_operand d s) xs ->
  forall pick immediate env k,
    staged_refs pick xs env k d s = interleaved N layout E sc immediate xs env k d s.
Proof.
  intros * Good pick immediate env k.
  rewrite (staged_references _ _ _ Good).
  symmetry. exact (interleaved_exact _ _ _ _ _ _ _ _ _ _ Good).
Qed.

Theorem staged_end : forall xs s, (forall d, Forall (ref_operand d s) xs) ->
  forall pick env k o, ends (staged_refs pick xs env k) s o <->
    ends (bind_after N layout E sc xs env k) s o.
Proof.
  intros * Good pick env k o. split;intros [n End];exists n;intros d High;
    [rewrite <- (staged_references _ _ _ (Good d) pick)|rewrite (staged_references _ _ _ (Good d))];
    now apply End.
Qed.

Theorem staged_wp : forall xs s, (forall d, Forall (ref_operand d s) xs) ->
  forall pick env k Q X, wp (staged_refs pick xs env k) Q X s <->
    wp (bind_after N layout E sc xs env k) Q X s.
Proof.
  intros * Good pick env k Q X. split;intros (o & End & Post);exists o;split;try assumption;
    [apply (proj1 (staged_end _ _ Good pick env k o))|apply (proj2 (staged_end _ _ Good pick env k o))];
    assumption.
Qed.
End Checks.
