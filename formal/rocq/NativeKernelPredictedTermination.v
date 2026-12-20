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
Import ListNotations.
Local Open Scope exec_scope.


Lemma local_copy_deeper : forall E a st d d' o, d <= d' ->
  copy_local E a d st = Some o -> copy_local E a d' st = Some o.
Proof.
  intros * Far Run.
  exact (heap_deeper kernel_names kernel_layout E
    [("Key"%string,RInt (KU 32));("Value"%string,RInt (KI 128))] 1 natural_order index_steady
    kernel_functions tb_copy_construct [RLoc (at_cell a)] st d d' o Far Run).
Qed.

Theorem local_copy_at : forall E a st P X,
  wp (copy_local E a) P X st ->
  forall d o, copy_local E a d st = Some o ->
  match o with
  | Returned s r => P s r
  | Raised s e => X s e
  | _ => False
  end.
Proof.
  intros * (out & [limit End] & Post) d o Run.
  pose proof (local_copy_deeper E a st d (d+limit) _ ltac:(lia) Run) as Same.
  rewrite (End (d+limit) ltac:(lia)) in Same. injection Same as <-. exact Post.
Qed.

Definition planned_result E h M n t R (o : outcome state rv) :=
  match o with
  | Returned s r =>
      predict_copy E h n t = CopyFits /\
      copy_constructed M t n s r /\ next s = finish_clone t (S n) /\
      clone_calls E (S n) (next s) (length (R : list (nat * Z)))
  | Raised s e =>
      memory s = M /\ only_allocation e /\ refused_copy E h n t (next s) e /\
      exists count j, predict_copy E h n t = CopyStops count j e /\
        count < length R /\ S n + count <= j < next s
  | _ => False
  end.

Theorem simulation_at_depth : forall E h M n a t R,
  arena_ok h -> table_holds index_domain index_less M a t -> below n M ->
  rows t = enc_terms R -> rows_fit R ->
  forall d o, planned_local E h n t a d (State M n) = Some o ->
    planned_result E h M n t R o.
Proof.
  intros * Ok Table Bound Rows Fit d o Run.
  pose proof (local_copy_at _ _ _ _ _ (planned_copy_local E h M n a t R Ok Table Bound Rows Fit)
    d o Run) as Post.
  destruct o as [s r|s e| |];try contradiction.
  - destruct Post as [Made [Ready More]].
    exact (conj (proj2 (predict_ready _ _ _ _) Ready) (conj Made More)).
  - destruct Post as (Keep & Class & _ & Abort).
    pose proof (refused_prediction _ _ _ _ _ _ Abort) as Where.
    rewrite (copied_count _ _ Rows) in Where.
    exact (conj Keep (conj Class (conj Abort Where))).
Qed.

Theorem predicted_termination : forall E h M n a t R,
  arena_ok h -> table_holds index_domain index_less M a t -> below n M ->
  rows t = enc_terms R -> rows_fit R ->
  exists o, ends (planned_local E h n t a) (State M n) o /\
    planned_result E h M n t R o.
Proof.
  intros * Ok Table Bound Rows Fit.
  destruct (planned_copy_local E h M n a t R Ok Table Bound Rows Fit) as (o & End & _).
  exists o. split;[exact End|]. destruct End as [d Run].
  exact (simulation_at_depth E h M n a t R Ok Table Bound Rows Fit d o (Run d (le_n _))).
Qed.

Theorem predict_return_iff : forall E h M n a t R,
  arena_ok h -> table_holds index_domain index_less M a t -> below n M ->
  rows t = enc_terms R -> rows_fit R ->
  (predict_copy E h n t = CopyFits <->
    exists d s r, planned_local E h n t a d (State M n) = Some (Returned s r)).
Proof.
  intros * Ok Table Bound Rows Fit. split.
  - intros Fits.
    destruct (predicted_termination E h M n a t R Ok Table Bound Rows Fit)
      as ([s r|s e| |] & [d Run] & Post);try contradiction.
    + exists d,s,r. exact (Run d (le_n _)).
    + destruct Post as (_ & _ & _ & k & j & Stop & _). congruence.
  - intros (d & s & r & Done).
    exact (proj1 (simulation_at_depth E h M n a t R Ok Table Bound Rows Fit d _ Done)).
Qed.

Theorem predict_raise_iff : forall E h M n a t R,
  arena_ok h -> table_holds index_domain index_less M a t -> below n M ->
  rows t = enc_terms R -> rows_fit R ->
  forall e, (exists count j, predict_copy E h n t = CopyStops count j e) <->
    exists d s, planned_local E h n t a d (State M n) = Some (Raised s e).
Proof.
  intros * Ok Table Bound Rows Fit e. split.
  - intros (count & j & Bad).
    destruct (predicted_termination E h M n a t R Ok Table Bound Rows Fit)
      as ([s r|s err| |] & [d Run] & Post);try contradiction.
    + destruct Post as [Pass _]. congruence.
    + destruct Post as (_ & _ & _ & k & i & Stop & _).
      assert (e = err) by congruence. subst err. exists d,s. exact (Run d (le_n _)).
  - intros (d & s & Done).
    destruct (simulation_at_depth E h M n a t R Ok Table Bound Rows Fit d _ Done)
      as (_ & _ & _ & k & i & Stop & _).
    now exists k,i.
Qed.
