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
Import ListNotations.
Local Open Scope exec_scope.


Lemma clocks_join : forall left right : list nat,
  StronglySorted lt left -> StronglySorted lt right ->
  (forall j k, In j left -> In k right -> j < k) ->
  StronglySorted lt (left ++ right).
Proof.
  intros left right L R. induction L as [|j tail L IH Small];intros Separate;[exact R|].
  constructor.
  - apply IH. intros a b A B. exact (Separate a b (or_intror A) B).
  - apply Forall_app. split;[exact Small|]. apply Forall_forall.
    intros k Member. exact (Separate j k (or_introl eq_refl) Member).
Qed.

Lemma scheduled_in : forall t n j, In j (clone_schedule t n) -> n < j < finish_clone t n.
Proof. intros. exact (proj1 (Forall_forall _ _) (schedule_interval _ _) _ H). Qed.

Theorem schedule_strict : forall t n, StronglySorted lt (clone_schedule t n).
Proof.
  induction t as [|l L a k v h r R];intros n;[constructor|].
  cbn [clone_schedule]. constructor.
  - apply clocks_join;[apply L|apply R|]. intros i j Left Right.
    pose proof (scheduled_in _ _ _ Left). pose proof (scheduled_in _ _ _ Right). lia.
  - apply Forall_forall. intros j Member. apply in_app_or in Member as [Left|Right].
    + pose proof (scheduled_in _ _ _ Left). lia.
    + pose proof (scheduled_in _ _ _ Right). pose proof (finish_duration l (6+n)). lia.
Qed.

Lemma sorted_unique_clocks : forall clocks, StronglySorted lt clocks -> NoDup clocks.
Proof.
  intros clocks Ordered. induction Ordered as [|i rest Ordered IH Larger];constructor;[|exact IH].
  intros Member. rewrite Forall_forall in Larger. specialize (Larger _ Member). lia.
Qed.

Theorem clock_position : forall t n i j clock,
  nth_error (clone_schedule t n) i = Some clock ->
  nth_error (clone_schedule t n) j = Some clock -> i = j.
Proof.
  intros * First Second. apply (proj1 (NoDup_nth_error _) (sorted_unique_clocks _ (schedule_strict t n))).
  - apply nth_error_Some. congruence.
  - congruence.
Qed.

Theorem completed_clocks : forall E t n limit, completed_clone E t n limit ->
  paid_clocks E n limit (clone_schedule t n).
Proof.
  intros * [-> All]. split;[pose proof (finish_duration t n);lia|].
  split;[apply schedule_strict|]. apply Forall_forall. intros j Member.
  rewrite Forall_forall in All. split;[pose proof (scheduled_in _ _ _ Member);lia|exact (All _ Member)].
Qed.

Lemma prefix_ordered : forall pre suffix, StronglySorted lt (pre ++ suffix) -> StronglySorted lt pre.
Proof.
  induction pre as [|j rest IH];intros suffix Order;[constructor|].
  apply StronglySorted_inv in Order as [More Larger].
  constructor;[exact (IH _ More)|exact (proj1 (proj1 (Forall_app _ _ _) Larger))].
Qed.

Lemma prefix_earlier : forall pre j tail,
  StronglySorted lt (pre ++ j :: tail) -> Forall (fun k => k < j) pre.
Proof.
  induction pre as [|k more IH];intros j tail Order;[constructor|].
  apply StronglySorted_inv in Order as [Rest Larger].
  constructor;[|exact (IH _ _ Rest)]. rewrite Forall_forall in Larger. apply Larger.
  apply in_or_app. now right;left.
Qed.

Theorem stopped_clocks : forall E t n limit e, stopped_clone E t n limit e ->
  exists paid j tail, clone_schedule t n = paid ++ j::tail /\
    paid_clocks E n j paid /\ serves_node E j = Some e /\ j < limit.
Proof.
  intros * (paid & j & tail & Eq & Approved & Denied).
  exists paid,j,tail. split;[exact Eq|]. split;[|exact Denied].
  pose proof (schedule_strict t n) as Order. rewrite Eq in Order.
  assert (Member : In j (clone_schedule t n)) by (rewrite Eq;apply in_or_app;now right;left).
  split;[pose proof (scheduled_in _ _ _ Member);lia|].
  split;[exact (prefix_ordered _ _ Order)|]. apply Forall_forall. intros i InPaid.
  rewrite Forall_forall in Approved. split;[|exact (Approved _ InPaid)].
  assert (Before : i < j) by exact (proj1 (Forall_forall _ _) (prefix_earlier _ _ _ Order) _ InPaid).
  assert (Inside : In i (clone_schedule t n)) by (rewrite Eq;apply in_or_app;now left).
  pose proof (scheduled_in _ _ _ Inside). lia.
Qed.
