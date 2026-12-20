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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* When each check immediately follows its expression, the parameter
   remains at the same position for its second action. *)
Fixpoint consecutive (steps : list nat) : list nat :=
  match steps with [] => [] | i::ps => i::i::consecutive ps end.

Theorem consecutive_size : forall plan, length (consecutive plan) = 2 * length plan.
Proof.
  induction plan as [|i ps IH];[reflexivity|]. cbn [consecutive length]. lia.
Qed.

Theorem consecutive_injective : forall a b, consecutive a = consecutive b -> a = b.
Proof.
  induction a as [|i a IH];intros [|j b] Eq;try reflexivity;try discriminate.
  injection Eq as -> _ Rest. now rewrite (IH _ Rest).
Qed.

Theorem consecutive_advance : forall i n, i <= n ->
  i < length (advance_slot i (ref_shape (S n))) /\
  advance_slot i (advance_slot i (ref_shape (S n))) = ref_shape n.
Proof.
  induction i as [|i IH];intros n Le.
  - split;[cbn;lia|reflexivity].
  - destruct n as [|n];[lia|]. destruct (IH n ltac:(lia)) as [Range Same].
    change (S i < S (length (advance_slot i (ref_shape (S n)))) /\
      2::advance_slot i (advance_slot i (ref_shape (S n))) = 2::ref_shape n).
    rewrite Same. split;[lia|reflexivity].
Qed.

Theorem consecutive_schedule : forall n plan,
  schedule (ref_shape n) (consecutive plan) <-> valid_positions n plan.
Proof.
  intros n plan. revert n. induction plan as [|i ps IH];intros [|n].
  - split;[intros;apply plan_zero;reflexivity|reflexivity].
  - split;[discriminate|intros [Bad _];discriminate].
  - split;[discriminate|intros [Bad _];discriminate].
  - cbn [consecutive]. rewrite !schedule_cons,plan_step.
    assert (Size : length (ref_shape (S n)) = S n) by (apply repeat_length).
    rewrite Size. split.
    + intros [Range [_ Full]]. rewrite (proj2 (consecutive_advance i n ltac:(lia))) in Full.
      split;[lia|now apply IH].
    + intros [Range Good]. destruct (consecutive_advance _ _ Range) as [Avail Same].
      rewrite Same. split;[lia|]. split;[assumption|now apply IH].
Qed.

Definition immediate_plans n := map consecutive (ballots n).

Theorem immediate_count : forall n, length (immediate_plans n) = fact n.
Proof. unfold immediate_plans. intros. now rewrite length_map,ballot_count. Qed.

Theorem immediate_distinct : forall n, NoDup (immediate_plans n).
Proof.
  intros n. unfold immediate_plans. pose proof (ballot_distinct n) as Unique.
  induction Unique as [|p ps Outside _ IH];constructor;[|assumption].
  intro Hit. apply in_map_iff in Hit as (q & Eq & Inside).
  apply consecutive_injective in Eq. now subst.
Qed.

Theorem immediate_included : forall n plan, In plan (immediate_plans n) -> In plan (ref_plans n).
Proof.
  intros * Member. apply in_map_iff in Member as (p & <- & Inside).
  apply (proj2 (schedules_exact _ (ref_positive n) _)),consecutive_schedule.
  now apply ballot_membership.
Qed.

Theorem immediate_characterization : forall n plan,
  In plan (immediate_plans n) <->
  In plan (ref_plans n) /\ exists steps, plan = consecutive steps.
Proof.
  intros. split.
  - intro Member. split;[now apply immediate_included|].
    apply in_map_iff in Member as (p & <- & _). now exists p.
  - intros [Member [p ->]]. apply in_map. apply ballot_membership,consecutive_schedule.
    now apply (proj1 (schedules_exact _ (ref_positive n) _)).
Qed.

Fixpoint paired_actions (steps : list nat) : bool :=
  match steps with
  | [] => true
  | i::j::ps => Nat.eqb i j && paired_actions ps
  | [_] => false
  end.

Theorem paired_consecutive : forall p, paired_actions (consecutive p) = true.
Proof.
  induction p;[reflexivity|]. cbn [consecutive paired_actions]. now rewrite Nat.eqb_refl,IHp.
Qed.

Theorem paired_iff : forall steps, paired_actions steps = true <-> exists p, steps = consecutive p.
Proof.
  intros steps. split.
  - revert steps. fix IH 1. intros [|i [|j ps]];try discriminate.
    + intros _. now exists [].
    + cbn [paired_actions]. rewrite andb_true_iff,Nat.eqb_eq. intros [-> Good].
      destruct (IH ps Good) as [p ->]. now exists (j::p).
  - intros [p ->]. apply paired_consecutive.
Qed.
