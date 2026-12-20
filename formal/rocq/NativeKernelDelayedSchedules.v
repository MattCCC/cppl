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
From CppL Require Import NativeKernelPairedSchedules.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition delayed_plans n := filter (fun p => negb (paired_actions p)) (ref_plans n).

Theorem delayed_characterization : forall n plan,
  In plan (delayed_plans n) <-> In plan (ref_plans n) /\ ~ In plan (immediate_plans n).
Proof.
  intros. unfold delayed_plans. rewrite filter_In,negb_true_iff,immediate_characterization.
  rewrite <- paired_iff. destruct (paired_actions plan);intuition congruence.
Qed.

Theorem delayed_distinct : forall n, NoDup (delayed_plans n).
Proof. intros. apply NoDup_filter,routes_distinct. Qed.

Theorem schedule_partition : forall n,
  Permutation (ref_plans n) (immediate_plans n ++ delayed_plans n).
Proof.
  intros. apply NoDup_Permutation.
  - apply routes_distinct.
  - apply disjoint_plans;[apply immediate_distinct|apply delayed_distinct|].
    intros p Member Delayed. apply delayed_characterization in Delayed. tauto.
  - intros p. rewrite in_app_iff,delayed_characterization.
    split.
    + intro Member. destruct (paired_actions p) eqn:Now.
      * left. rewrite immediate_characterization,<- paired_iff. now split.
      * right. split;[assumption|]. rewrite immediate_characterization,<- paired_iff.
        intros [_ Fail]. congruence.
    + intros [Now|[Member _]];[now apply immediate_included|assumption].
Qed.

Theorem delayed_count : forall n, length (delayed_plans n) + fact n = ref_count n.
Proof.
  intros. pose proof (Permutation_length (schedule_partition n)) as Size.
  rewrite length_app,immediate_count in Size. unfold ref_count. lia.
Qed.

Theorem immediate_factor : forall n, fact n <= ref_count n.
Proof. intros. pose proof (delayed_count n). lia. Qed.

Theorem delayed_nonempty : forall n, 2 <= n -> exists p, In p (delayed_plans n).
Proof.
  intros [|[|n]] Lower;try lia.
  pose proof (ref_step (S n)) as Step.
  pose proof (immediate_factor (S n)) as Le.
  pose proof (positive_factorial (S n)) as Pos.
  pose proof (delayed_count (S (S n))) as Count.
  destruct (delayed_plans (S (S n))) as [|p ps];[|exists p;now left].
  change (0 + S (S n) * fact (S n) = ref_count (S (S n))) in Count.
  assert (1 < 2 * S n + 1) by lia.
  assert (fact (S n) < (2 * S n + 1) * ref_count (S n)) by nia. nia.
Qed.

Definition field_counts_for (plans : nat -> list (list nat)) :=
  amount (map (fun n => length (plans n)) field_arities).

Lemma field_count_add : forall ns,
  amount (map (fun n => length (ref_plans n)) ns) =
  amount (map (fun n => length (immediate_plans n)) ns) +
  amount (map (fun n => length (delayed_plans n)) ns).
Proof.
  induction ns as [|n ns IH];[reflexivity|]. cbn [map amount].
  rewrite immediate_count,IH. pose proof (delayed_count n) as Count.
  unfold ref_count in Count. lia.
Qed.

Theorem field_plan_partition :
  field_counts_for ref_plans =
  field_counts_for immediate_plans + field_counts_for delayed_plans.
Proof. exact (field_count_add field_arities). Qed.

Theorem ref_pair_count : ref_count 2 = 6 /\ length (delayed_plans 2) = 4.
Proof. vm_compute. now split. Qed.

Theorem ref_triple_count : ref_count 3 = 90 /\ length (delayed_plans 3) = 84.
Proof.
  assert (Count : ref_count 3 = 90).
  { rewrite (ref_step 2),(proj1 ref_pair_count). reflexivity. }
  split;[assumption|]. pose proof (delayed_count 3). rewrite Count in H. change (length (delayed_plans 3) + 6 = 90) in H. lia.
Qed.

Theorem field_plan_counts :
  field_counts_for ref_plans = 390 /\ field_counts_for immediate_plans = 58 /\
    field_counts_for delayed_plans = 332.
Proof.
  assert (All : field_counts_for ref_plans = 390) by (vm_compute;reflexivity).
  assert (Immediate : field_counts_for immediate_plans = 58) by (vm_compute;reflexivity).
  pose proof field_plan_partition. lia.
Qed.
