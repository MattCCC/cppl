From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxMachine NativeCxxHeap NativeKernelOrderedTable NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
From CppL Require Import NativeKernelWalkDecode.
From CppL Require Import NativeKernelWalkTargets NativeKernelWalkStep.
From CppL Require Import NativeKernelWalkFirst.
From CppL Require Import NativeKernelWalkErase NativeKernelWalkSibling NativeKernelWalkParent.
From CppL Require Import NativeKernelWalkClock.
From CppL Require Import NativeKernelWalkLinks NativeKernelWalkKeep.
From CppL Require Import NativeKernelWalkMinimum.
From CppL Require Import NativeKernelWalkDescent NativeKernelWalkClimb.
From CppL Require Import NativeKernelWalkChain.
From CppL Require Import NativeKernelWalkInorder.
From CppL Require Import NativeKernelWalkStop NativeKernelWalkSeek NativeKernelWalkRows.
From CppL Require Import NativeKernelWalkScan.
Import ListNotations.
Local Open Scope Z_scope.

Theorem first_budget : forall t,
  (5 * left_height t <= cursor_bound t 3)%nat.
Proof. unfold cursor_bound. intros. pose proof (height_bounded t). lia. Qed.

Theorem scan_exact : forall m place t, linked_tree m place 0 t ->
  forall (r : bank) limit fuel, r 2 = tree_root place t -> (cursor_bound t 3 <= limit)%nat ->
  scan_table m limit fuel r =
    if Nat.leb (length (rows t)) fuel then Some (tree_order place t) else None.
Proof.
  intros * T r limit fuel Root Bound. unfold scan_table. rewrite Root.
  destruct (Z.eq_dec (tree_root place t) 0) as [Zero|NZ].
  - assert (Empty : t = Leaf).
    { destruct t;[reflexivity|]. exfalso. apply (proj2 (linked_nonzero _ _ _ _ T));[discriminate|exact Zero]. }
    subst t. reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) NZ).
    pose proof (proj1 (linked_nonzero _ _ _ _ T) NZ) as N.
    destruct (start_cursor_ready _ _ _ _ T N r limit Root (Nat.le_trans _ _ _ (first_budget t) Bound))
      as (u & E & Hit & _). rewrite E.
    destruct (minimum_first place t N) as (rest & Head).
    assert (At : at_successor u (next_node (tree_order place t) None)).
    { rewrite Head. exact Hit. }
    pose proof (scan_chain _ _ _ (successive_more _ _ _ _ _ (ordered_traversal _ _ _ T) Bound)
      u true fuel At) as Result.
    rewrite order_rows_length in Result.
    assert (Pc : destination_pc (next_node (tree_order place t) None) = 104)
      by (rewrite Head;reflexivity).
    rewrite Pc in Result. exact Result.
Qed.

Theorem scan_success : forall m place t (r : bank) limit fuel xs, linked_tree m place 0 t ->
  r 2 = tree_root place t -> (cursor_bound t 3 <= limit)%nat ->
  (scan_table m limit fuel r = Some xs <->
    (length (rows t) <= fuel)%nat /\ xs = tree_order place t).
Proof.
  intros * T P Bound. rewrite (scan_exact _ _ _ T _ _ _ P Bound).
  destruct (Nat.leb_spec0 (length (rows t)) fuel).
  - split;[injection 1 as <-;auto|intros [_ ->];reflexivity].
  - split;[discriminate|tauto].
Qed.

Theorem scan_short : forall m place t (r : bank) limit fuel, linked_tree m place 0 t ->
  r 2 = tree_root place t -> (cursor_bound t 3 <= limit)%nat ->
  (scan_table m limit fuel r = None <-> (fuel < length (rows t))%nat).
Proof.
  intros * T P Bound. rewrite (scan_exact _ _ _ T _ _ _ P Bound).
  destruct (Nat.leb_spec0 (length (rows t)) fuel);split;try discriminate;intros;try reflexivity;lia.
Qed.

Theorem scan_no_duplicates : forall m place t (r : bank) limit fuel xs, linked_tree m place 0 t ->
  r 2 = tree_root place t -> (cursor_bound t 3 <= limit)%nat ->
  NoDup (tree_order place t) -> scan_table m limit fuel r = Some xs -> NoDup xs.
Proof.
  intros * T P Bound Unique E. apply (scan_success _ _ _ _ _ _ _ T P Bound) in E as [_ ->].
  exact Unique.
Qed.
