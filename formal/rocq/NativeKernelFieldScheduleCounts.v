From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelNamedSites NativeKernelMemberOperands.
From CppL Require Import NativeKernelParameterTasks NativeKernelSerialTasks NativeKernelTaskEvaluation NativeKernelMemberSites.
From CppL Require Import NativeKernelReferenceTasks.
From CppL Require Import NativeKernelTaskSlots NativeKernelTaskSchedule NativeKernelTaskRoutes NativeKernelTaskCardinality NativeKernelStagedCall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition ref_shape n := List.repeat 2 n.
Definition ref_plans n := schedules (ref_shape n).
Definition ref_count n := length (ref_plans n).

Theorem ref_positive : forall n, nonempty_slots (ref_shape n).
Proof. induction n;constructor;[lia|assumption]. Qed.

Theorem ref_actions : forall n, amount (ref_shape n) = 2 * n.
Proof.
  induction n as [|n IH];[reflexivity|]. change (2 + amount (ref_shape n) = 2 * S n). lia.
Qed.

Theorem ref_internal : forall n, internal_orders (ref_shape n) = Nat.pow 2 n.
Proof.
  induction n as [|n IH];[reflexivity|].
  change (2 * internal_orders (ref_shape n) = 2 * Nat.pow 2 n). now rewrite IH.
Qed.

Theorem ref_factorial : forall n, ref_count n * Nat.pow 2 n = fact (2*n).
Proof.
  intros n. pose proof (schedules_count _ (ref_positive n)) as Eq.
  rewrite ref_actions,ref_internal in Eq. exact Eq.
Qed.

Theorem ref_plan_length : forall n p, In p (ref_plans n) -> length p = 2*n.
Proof.
  intros * Member. apply (proj1 (schedules_exact _ (ref_positive n) _)) in Member.
  rewrite <- ref_actions. exact (schedule_length _ _ (ref_positive n) Member).
Qed.

Theorem ref_step : forall n, ref_count (S n) = S n * (2*n+1) * ref_count n.
Proof.
  intros n. pose proof (ref_factorial (S n)) as Big.
  replace (2 * S n) with (S (S (2*n))) in Big by lia.
  change (ref_count (S n) * (2 * Nat.pow 2 n) = S (S (2*n)) * (S (2*n) * fact (2*n))) in Big.
  rewrite <- ref_factorial in Big.
  assert (Pos : 0 < 2 * Nat.pow 2 n).
  { assert (Power : Nat.pow 2 n <> 0) by (apply Nat.pow_nonzero;lia). lia. }
  apply (Nat.mul_cancel_r _ _ (2 * Nat.pow 2 n));[lia|].
  rewrite Big. ring.
Qed.

Theorem ref_strict : forall n, 0 < n -> ref_count n < ref_count (S n).
Proof.
  intros n Pos. rewrite ref_step. assert (Nonzero : 0 < ref_count n).
  { exact (schedules_nonzero _ (ref_positive n)). }
  assert (1 < S n * (2 * n + 1)) by nia. nia.
Qed.

Theorem ref_shape_actual : forall N layout E sc xs,
  slots (pending_parameters N layout E sc xs) = ref_shape (length xs).
Proof.
  intros N layout E sc xs. induction xs as [|a xs IH];[reflexivity|].
  change (2::slots (pending_parameters N layout E sc xs) = 2::ref_shape (length xs)).
  now rewrite IH.
Qed.

Theorem field_slots : forall E sc env i f stmt ty es d s,
  applicable E sc env i f stmt ty es d s ->
  slots (pending_parameters kernel_names kernel_layout E (scope_of f)
    (combine (fn_params f) (actual_operands E sc env es))) = ref_shape (length (fn_params f)).
Proof.
  intros * Ready. destruct Ready as [_ _ _ _ Size _ _ _].
  rewrite ref_shape_actual,(proj2 (proj2 (paired_exact _ _ _ _ Size))). reflexivity.
Qed.

Definition field_arities := map (fun p => length (snd p)) field_sites.
Definition arity_counts :=
  (count_occ Nat.eq_dec field_arities 2, count_occ Nat.eq_dec field_arities 3,
   count_occ Nat.eq_dec field_arities 4, count_occ Nat.eq_dec field_arities 5).

Theorem field_distribution : arity_counts = (20,3,0,0).
Proof. vm_compute. reflexivity. Qed.
