From Stdlib Require Import ZArith String List Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert.
From CppL Require Import NativeKernelOrderedTableCopy NativeKernelLinearState
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule.
From CppL Require Import NativeCxxPlatform NativeKernelScalarCloneNode.
From CppL Require Import NativeKernelCloneCalls.
Import ListNotations.
Local Open Scope exec_scope.


Definition paid_clocks E first limit clocks :=
  first <= limit /\ StronglySorted lt clocks /\
  Forall (fun j => first <= j < limit /\ serves_node E j = None) clocks.

Theorem list_calls : forall E first limit count, clone_calls E first limit count ->
  exists clocks, length clocks = count /\ paid_clocks E first limit clocks.
Proof.
  intros * Run. induction Run as [lo hi Bound|lo j hi count Low Grant Calls IH].
  - exists []. split;[reflexivity|]. split;[exact Bound|]. split;constructor.
  - destruct IH as (clocks & Size & After & Order & Services).
    exists (j::clocks). split;[cbn;congruence|]. split;[lia|]. split.
    + constructor;[exact Order|]. eapply Forall_impl;[|exact Services]. cbv beta. intros k [[L R] _]. lia.
    + constructor;[split;[lia|exact Grant]|].
      eapply Forall_impl;[|exact Services]. cbv beta.
      intros k [[L R] G]. split;[lia|exact G].
Qed.

Theorem clocks_calls : forall E clocks first limit,
  paid_clocks E first limit clocks -> clone_calls E first limit (length clocks).
Proof.
  induction clocks as [|j clocks IH];intros first limit [Bound [Order Paid]].
  - constructor. exact Bound.
  - apply Forall_cons_iff in Paid as [[[Low High] Grant] Tail].
    apply StronglySorted_inv in Order as [Sorted Higher].
    cbn [length]. econstructor;[exact Low|exact Grant|]. apply IH.
    split;[lia|]. split;[exact Sorted|]. apply Forall_forall. intros k Member.
    rewrite Forall_forall in Tail,Higher.
    destruct (Tail _ Member) as [[L R] G]. specialize (Higher _ Member).
    split;[lia|exact G].
Qed.

Theorem denial_clocks : forall E first limit count e,
  copy_denied E first limit count e <->
    exists clocks j, length clocks < count /\ paid_clocks E first j clocks /\
      j < limit /\ serves_node E j = Some e.
Proof.
  intros. split.
  - intros (paid & j & Less & Calls & Time & Bad).
    destruct (list_calls _ _ _ _ Calls) as (clocks & Size & Paid).
    exists clocks,j. rewrite Size. exact (conj Less (conj Paid (conj Time Bad))).
  - intros (clocks & j & Less & Paid & Time & Bad).
    exists (length clocks),j. exact (conj Less (conj (clocks_calls _ _ _ _ Paid) (conj Time Bad))).
Qed.

Lemma no_denial : forall E first limit count e, copy_denied E first limit count e ->
  (forall j, first <= j < limit -> serves_node E j = None) -> False.
Proof.
  intros * (paid & j & Less & Calls & Time & Bad) All.
  pose proof (clone_window _ _ _ _ Calls). specialize (All j ltac:(lia)). congruence.
Qed.

Lemma no_grants : forall E first limit count, clone_calls E first limit count ->
  (forall j, first <= j < limit -> serves_node E j <> None) -> count = 0.
Proof.
  intros * Calls NonePaid. destruct Calls as [|lo j hi k L G More];[reflexivity|].
  pose proof (clone_window _ _ _ _ More). exfalso. exact (NonePaid j ltac:(lia) G).
Qed.

Lemma empty_subtree_paid : forall E first limit count, clone_calls E first limit count ->
  limit = first -> count = 0.
Proof. intros * Calls Same. pose proof (clone_window _ _ _ _ Calls). lia. Qed.

Theorem tight_service_window : forall E first limit count, clone_calls E first limit count ->
  limit = first + count -> forall j, first <= j < limit -> serves_node E j = None.
Proof.
  intros * Run. induction Run as [lo hi Bound|lo i hi n Begin Grant More IH];
    intros Tight j Range;[lia|].
  pose proof (clone_window _ _ _ _ More).
  destruct (Nat.eq_dec i j) as [->|Other];[exact Grant|]. apply IH;lia.
Qed.
