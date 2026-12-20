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
Import ListNotations.
Local Open Scope exec_scope.


(* The clone parameter consumes one cell even for a leaf. For a branch
   the next acquisition precedes the two constructor cells. The node
   and its owner then precede both child calls. Refresh uses two cells. *)
Fixpoint finish_clone t n :=
  match t with
  | Leaf => S n
  | Branch l _ _ _ _ r => S (S (finish_clone r (finish_clone l (6+n))))
  end.

Fixpoint clone_schedule t n : list nat :=
  match t with
  | Leaf => []
  | Branch l _ _ _ _ r =>
      S n :: (clone_schedule l (6+n) ++ clone_schedule r (finish_clone l (6+n)))
  end.

Definition approves E j := serves_node E j = None.
Definition first_rejection E ticks limit e :=
  exists paid j tail, ticks = paid ++ j::tail /\
    Forall (approves E) paid /\ serves_node E j = Some e /\ j < limit.
Definition completed_clone E t first limit :=
  limit = finish_clone t first /\ Forall (approves E) (clone_schedule t first).
Definition stopped_clone E t first limit e :=
  first_rejection E (clone_schedule t first) limit e.

Lemma schedule_length : forall t n, length (clone_schedule t n) = length (cells t).
Proof.
  induction t as [|l L a k v h r R];intros n;[reflexivity|].
  cbn [clone_schedule cells length]. rewrite !length_app,L,R. cbn [length]. lia.
Qed.

Lemma finish_duration : forall t n, finish_clone t n = n + 9 * length (cells t) + 1.
Proof.
  induction t as [|l L a k v h r R];intros n.
  - cbn [finish_clone length cells]. lia.
  - cbn [finish_clone cells]. rewrite length_app,R,L. cbn [length]. lia.
Qed.

Theorem schedule_interval : forall t n,
  Forall (fun j => n < j < finish_clone t n) (clone_schedule t n).
Proof.
  induction t as [|l L a k v h r R];intros n;[constructor|].
  cbn [clone_schedule finish_clone]. constructor.
  - rewrite !finish_duration. lia.
  - apply Forall_app. split.
    + eapply Forall_impl;[|exact (L (6+n))]. cbv beta. intros j Time.
      rewrite (finish_duration r). lia.
    + eapply Forall_impl;[|exact (R (finish_clone l (6+n)))]. cbv beta. intros j Time.
      pose proof (finish_duration l (6+n)). lia.
Qed.

Theorem reject_head : forall E j tail limit e,
  serves_node E j = Some e -> j < limit -> first_rejection E (j::tail) limit e.
Proof.
  intros * Answer Time. exists [],j,tail. split;[reflexivity|].
  split;[constructor|exact (conj Answer Time)].
Qed.

Theorem reject_suffix : forall E prefix ticks limit e,
  Forall (approves E) prefix -> first_rejection E ticks limit e ->
  first_rejection E (prefix ++ ticks) limit e.
Proof.
  intros * Before (paid & j & tail & -> & All & Bad).
  exists (prefix ++ paid),j,tail. split;[now rewrite app_assoc|].
  split;[now apply Forall_app|exact Bad].
Qed.

Theorem reject_prefix : forall E ticks suffix limit e,
  first_rejection E ticks limit e -> first_rejection E (ticks ++ suffix) limit e.
Proof.
  intros * (paid & j & tail & -> & Rest). exists paid,j,(tail ++ suffix).
  split;[now rewrite <- app_assoc|exact Rest].
Qed.

Theorem reject_later : forall E ticks limit e later,
  first_rejection E ticks limit e -> limit <= later -> first_rejection E ticks later e.
Proof.
  intros * (paid & j & tail & -> & All & Bad & Time) Later. exists paid,j,tail.
  exact (conj eq_refl (conj All (conj Bad (Nat.lt_le_trans _ _ _ Time Later)))).
Qed.

Theorem reject_excludes_success : forall E ticks limit e,
  first_rejection E ticks limit e -> ~ Forall (approves E) ticks.
Proof.
  intros * (paid & j & tail & -> & _ & Bad & _) All.
  apply Forall_app in All as [_ Rest]. apply Forall_cons_iff in Rest as [Grant _].
  unfold approves in Grant. congruence.
Qed.
