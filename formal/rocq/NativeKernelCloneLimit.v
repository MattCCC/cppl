From Stdlib Require Import ZArith String List Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert.
From CppL Require Import NativeKernelOrderedTableCopy NativeKernelLinearState
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule.
From CppL Require Import NativeCxxPlatform NativeKernelScalarCloneNode.
From CppL Require Import NativeKernelCloneCalls NativeKernelCloneClocks.
From CppL Require Import NativeKernelCloneSchedule.
From CppL Require Import NativeKernelClockOrder.
Import ListNotations.
Local Open Scope exec_scope.


(* Reject the first acquisition without a physical slot. The policy
   otherwise retains every decision at its original source clock. *)
Definition stop_at E (ticks : list nat) slots :=
  match nth_error ticks slots with
  | None => E
  | Some stop => allocation_policy E
      (fun j i request => Nat.eqb j stop || refuses E j i request)
  end.

Theorem service_at_limit : forall E ticks slots j,
  nth_error ticks slots = Some j ->
  serves_node (stop_at E ticks slots) j = Some AllocationFailure.
Proof.
  intros * Hit. unfold stop_at. rewrite Hit.
  cbn [serves_node serve demand_of bytes allocation_policy object_size object_alignment refuses].
  rewrite (proj2 (Z.ltb_ge _ _) (object_bounded E (RClass s_node))),Nat.eqb_refl. reflexivity.
Qed.

Theorem other_service : forall E ticks slots j,
  nth_error ticks slots <> Some j ->
  serves_node (stop_at E ticks slots) j = serves_node E j.
Proof.
  intros * Away. unfold stop_at. destruct (nth_error ticks slots) as [k|];[|reflexivity].
  cbn [serves_node serve demand_of bytes allocation_policy object_size object_alignment refuses].
  destruct (Nat.eqb_spec j k);[congruence|reflexivity].
Qed.

Theorem previous_service : forall E t n slots i j,
  i < slots -> nth_error (clone_schedule t n) i = Some j ->
  serves_node (stop_at E (clone_schedule t n) slots) j = serves_node E j.
Proof.
  intros * Less Hit. apply other_service. intros Same.
  pose proof (clock_position _ _ _ _ _ Hit Same). lia.
Qed.

Theorem all_services : forall E ticks slots,
  Forall (approves (stop_at E ticks slots)) ticks <->
    length ticks <= slots /\ Forall (approves E) ticks.
Proof.
  intros E ticks slots. destruct (nth_error ticks slots) as [j|] eqn:Limit.
  - assert (Less : slots < length ticks) by (apply nth_error_Some;congruence).
    split;[|lia]. intros All. rewrite Forall_forall in All.
    specialize (All _ (nth_error_In _ _ Limit)). unfold approves in All.
    rewrite (service_at_limit E _ _ _ Limit) in All. discriminate.
  - pose proof (proj1 (nth_error_None _ _) Limit) as Bound.
    unfold stop_at. rewrite Limit. tauto.
Qed.

Theorem paid_before_limit : forall E ticks slots paid remaining,
  ticks = paid ++ remaining -> Forall (approves (stop_at E ticks slots)) paid ->
  length paid <= slots /\ Forall (approves E) paid.
Proof.
  intros * -> Paid.
  assert (Bound : length paid <= slots).
  { destruct (le_lt_dec (length paid) slots) as [Enough|Short];[exact Enough|].
    destruct (nth_error paid slots) as [j|] eqn:Hit.
    - rewrite Forall_forall in Paid. specialize (Paid _ (nth_error_In _ _ Hit)).
      unfold approves in Paid. rewrite (service_at_limit E _ _ j) in Paid;[discriminate|].
      now rewrite nth_error_app1 by exact Short.
    - apply nth_error_None in Hit. lia. }
  split;[exact Bound|].
  eapply Forall_impl;[|exact Paid]. intros j Grant. unfold approves in *.
  destruct (nth_error (paid ++ remaining) slots) as [k|] eqn:Limit.
  - destruct (Nat.eq_dec j k) as [->|Ne].
    + rewrite (service_at_limit _ _ _ _ Limit) in Grant. discriminate.
    + rewrite other_service in Grant;[exact Grant|congruence].
  - rewrite other_service in Grant;[exact Grant|congruence].
Qed.

Theorem limited_refusal : forall E t n slots paid j tail e,
  clone_schedule t n = paid ++ j::tail ->
  Forall (approves (stop_at E (clone_schedule t n) slots)) paid ->
  serves_node (stop_at E (clone_schedule t n) slots) j = Some e ->
  length paid <= slots /\ Forall (approves E) paid /\
  ((length paid < slots /\ serves_node E j = Some e) \/
   (length paid = slots /\ e = AllocationFailure)).
Proof.
  intros * Eq All Bad.
  destruct (paid_before_limit _ _ _ _ _ Eq All) as [Size Grants].
  split;[exact Size|]. split;[exact Grants|].
  assert (Hit : nth_error (clone_schedule t n) (length paid) = Some j).
  { rewrite Eq,nth_error_app2 by lia. now rewrite Nat.sub_diag. }
  destruct (Nat.eq_dec (length paid) slots) as [Equal|Other].
  - subst slots. rewrite (service_at_limit E _ _ _ Hit) in Bad. right. split;congruence.
  - left. split;[lia|].
    rewrite <- (previous_service E t n slots (length paid) j ltac:(lia) Hit). exact Bad.
Qed.
