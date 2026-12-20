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


Definition input_tasks E sc env f es := combine (fn_params f) (actual_operands E sc env es).
Definition task_entry E sc env f es d s :=
  staged_entry kernel_names kernel_layout E (scope_of f) (S d) s (input_tasks E sc env f es) [].
Definition task_body E f stmt ty d active :=
  continue_body kernel_names kernel_global kernel_layout E kernel_tables
    (kernel_at E d) (scope_of f) ty stmt active.

Definition protected_answer (flag : bool) (x : option (outcome state rv)) :=
  match flag,x with true,Some (Raised _ _) => Some Terminated | _,_ => x end.

Lemma protect_point : forall flag m d s, guard_exit flag m d s = protected_answer flag (m d s).
Proof. intros [] m d s;unfold guard_exit,quiet;destruct (m d s) as [[| | |]|];reflexivity. Qed.

Theorem protect_undefined : forall flag x, protected_answer flag x = Some Undefined <->
  x = Some Undefined.
Proof. intros [] [[| | |]|];cbn [protected_answer];split;congruence. Qed.

Theorem protect_none : forall flag x, protected_answer flag x = None <-> x = None.
Proof. intros [] [[| | |]|];cbn [protected_answer];split;congruence. Qed.

Theorem protect_termination : forall flag x, protected_answer flag x = Some Terminated <->
  x = Some Terminated \/ (flag = true /\ exists t e, x = Some (Raised t e)).
Proof.
  intros [] [[t v|t e| |]|];cbn [protected_answer];split;try discriminate;try solve [intros;now left|reflexivity];
    try solve [intros [Bad|[F [u [a Eq]]]];congruence].
  intro. right. split;[reflexivity|now exists t,e].
Qed.

Theorem protect_exception : forall flag x t e, protected_answer flag x = Some (Raised t e) <->
  flag = false /\ x = Some (Raised t e).
Proof. intros [] [[| | |]|] u error;cbn [protected_answer];intuition congruence. Qed.

Section Entry.
Variables (E : platform) (sc : scope) (env : environment) (i : BinNums.positive)
  (f : func) (stmt : stmt) (ty : result_kind) (es : list expr) (d : nat) (s : state).
Hypothesis Ready : applicable E sc env i f stmt ty es (S d) s.

Let xs := input_tasks E sc env f es.
Let entry := task_entry E sc env f es d s.
Let body := task_body E f stmt ty d.
Let source := ordinary_expression E sc env i es (S d) s.

Lemma task_entry_exact :
  source = match entry with
    | None => Some Undefined
    | Some active => protected_answer (fn_noexcept f) (body active (S d) s)
    end.
Proof.
  unfold source.
  rewrite <- (staged_expression_exact _ _ _ (replay_tasks []) _ _ _ _ _ _ _ Ready).
  unfold staged_expression,staged_call. rewrite protect_point.
  rewrite (preflight_run kernel_names kernel_layout E (scope_of f) (S d) s _
    (direct_reads _ _ _ _ _ _ _ _ _ _ Ready)).
  fold xs. change (protected_answer (fn_noexcept f)
    (match entry with Some active => body active (S d) s | None => Some Undefined end) =
    match entry with Some active => protected_answer (fn_noexcept f) (body active (S d) s)
    | None => Some Undefined end).
  destruct entry;[reflexivity|]. now destruct (fn_noexcept f).
Qed.

Theorem task_entry_undefined : source = Some Undefined <->
  entry = None \/ exists active, entry = Some active /\ body active (S d) s = Some Undefined.
Proof.
  rewrite task_entry_exact. destruct entry as [active|].
  - rewrite protect_undefined. split;[intro Step;right;now exists active|].
    intros [Bad|(a & Eq & Step)];[discriminate|injection Eq as <-;assumption].
  - split;[intro;now left|reflexivity].
Qed.

Theorem task_entry_none : source = None <->
  exists active, entry = Some active /\ body active (S d) s = None.
Proof.
  rewrite task_entry_exact. destruct entry as [active|].
  - rewrite protect_none. split;[intro Step;now exists active|].
    intros (a & Eq & Step). injection Eq as <-. assumption.
  - split;[discriminate|intros (a & Bad & _);discriminate].
Qed.

Theorem task_entry_exception : forall t e, source = Some (Raised t e) <->
  fn_noexcept f = false /\ exists active, entry = Some active /\ body active (S d) s = Some (Raised t e).
Proof.
  intros. rewrite task_entry_exact. destruct entry as [active|].
  - rewrite protect_exception. split.
    + intros [Free Run]. split;[assumption|now exists active].
    + intros [Free (a & Eq & Step)]. injection Eq as <-. now split.
  - split;[discriminate|intros [_ (a & Bad & _)];discriminate].
Qed.

Theorem task_entry_terminal : source = Some Terminated <->
  exists active, entry = Some active /\
    (body active (S d) s = Some Terminated \/
      (fn_noexcept f = true /\ exists t e, body active (S d) s = Some (Raised t e))).
Proof.
  rewrite task_entry_exact. destruct entry as [active|].
  - rewrite protect_termination. split;[intro Step;now exists active|].
    intros (a & Eq & Step). injection Eq as <-. assumption.
  - split;[discriminate|intros (a & Bad & _);discriminate].
Qed.
End Entry.
