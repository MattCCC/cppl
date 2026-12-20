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
From CppL Require Import NativeKernelCloneLimit NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelNodeReservations NativeKernelNodeAttempts NativeKernelNodeRetry NativeKernelMeasuredClone NativeKernelMeasuredCopy NativeKernelSubtractCopy NativeKernelOrderedTableHistory NativeKernelPlacedSubtract NativeKernelScopedRecovery NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelEventCosts NativeKernelIssuedGrants NativeKernelAllocationRetirement NativeKernelCloneLog.
From CppL Require Import NativeKernelCloneSlots NativeKernelImageStorage NativeKernelAllocationCoverage.
From CppL Require Import NativeKernelSourceRefusal.
From CppL Require Import NativeKernelPlannedCopy.
From CppL Require Import NativeKernelPredictCopy NativeKernelSubtractTraversal.
From CppL Require Import NativeKernelPredictedTermination.
Import ListNotations.
Local Open Scope exec_scope.


Definition prefix_addresses E h t k := firstn k (attempted_nodes E (inventory h) (length (cells t))).
Definition refusal_events E h t k := node_cycle E (serial h) (prefix_addresses E h t k).
Definition after_refusal h k := Arena (serial h + k) (active h).

Theorem predicted_prefix : forall E h n t limit e count j,
  refused_copy E h n t limit e -> predict_copy E h n t = CopyStops count j e ->
  refusal_prefix E h t n limit e count /\
  nth_error (clone_schedule t (S n)) count = Some j /\ S n <= j < limit.
Proof.
  intros * (k & ps & full & Prefix & _) Predicted.
  destruct (predict_refused _ _ _ _ _ _ _ Prefix) as (i & Answer & Info).
  rewrite Answer in Predicted. injection Predicted as <- <-. exact (conj Prefix Info).
Qed.

Theorem predicted_release : forall E h n t limit e count j,
  refused_copy E h n t limit e -> predict_copy E h n t = CopyStops count j e ->
  scoped_run h (refusal_events E h t count) (after_refusal h count) [].
Proof.
  intros * (k & ps & full & Prefix & -> & _ & _ & _ & Clock & Closed & _) Predicted.
  destruct (predict_refused _ _ _ _ _ _ _ Prefix) as (i & Answer & _).
  rewrite Answer in Predicted. injection Predicted as <- <-.
  rewrite Clock in Closed. exact Closed.
Qed.

Theorem predicted_capacity : forall E h n t limit e count j,
  refused_copy E h n t limit e -> predict_copy E h n t = CopyStops count j e ->
  ((space_for E (inventory h) (S count) /\ serves_node E j = Some e) \/
    (~ space_for E (inventory h) (S count) /\ e = AllocationFailure /\
      exists full, replay_events h (grant_nodes E (serial h) (prefix_addresses E h t count)) = Some full /\
      forall p, room_for E (inventory full) p <> true)).
Proof.
  intros * Abort Predicted.
  destruct (predicted_prefix _ _ _ _ _ _ _ _ Abort Predicted) as [Prefix [Nth _]].
  destruct Abort as (k & ps & full & Paid & -> & _ & _ & Run & _ & _ & End).
  destruct (refusal_unique _ _ _ _ _ _ _ _ _ _ Prefix Paid) as [<- _].
  destruct End as [[Early Fit]|[_ [Bad [NoSpace Impossible]]]].
  - left. split;[exact Fit|]. destruct Prefix as (pre & i & rest & Eq & <- & _ & _ & Why).
    rewrite Eq,nth_error_app2 in Nth by lia. rewrite Nat.sub_diag in Nth. injection Nth as ->.
    destruct Why as [[_ Allowed]|[Last _]];[exact Allowed|lia].
  - right. split;[exact NoSpace|]. split;[exact Bad|].
    exists full. exact (conj Run Impossible).
Qed.

Theorem predicted_retirement : forall E h n t limit e k j,
  refused_copy E h n t limit e -> predict_copy E h n t = CopyStops k j e ->
  let events := refusal_events E h t k in let after := after_refusal h k in
  length events = 2*k /\ issued events = seq (serial h) k /\
  (forall id, serial h <= id < serial h+k ->
    forall tail final, replay_events after tail = Some final ->
    forall addr, arena_step final (DropBlock id addr) = None).
Proof.
  intros * Stop Prediction events after.
  pose proof (predicted_release _ _ _ _ _ _ _ _ Stop Prediction) as Scope.
  destruct (scoped_retirement _ _ _ Scope) as [Size [_ Gone]].
  pose proof (proj1 (proj2 Scope)) as Run.
  pose proof (serial_exact _ _ _ Run) as Clock.
  cbn [after_refusal serial] in Clock,Size.
  split;[unfold events;lia|]. split.
  - unfold events. rewrite (issued_seq _ _ _ Run). f_equal. lia.
  - intros id InRange. apply Gone. apply (proj2 (issued_range _ _ _ _ Run)). exact InRange.
Qed.
