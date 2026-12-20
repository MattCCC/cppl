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
From CppL Require Import NativeKernelWalkScanExact.
From CppL Require Import NativeKernelWalkDistinct.
Import ListNotations.
Local Open Scope Z_scope.

Theorem unique_index : forall (xs : list Z) i j a,
  NoDup xs -> nth_error xs i = Some a -> nth_error xs j = Some a -> i = j.
Proof.
  intros xs i j a Unique. revert i j.
  induction Unique as [|p tail Fresh D IH];intros [|i] [|j] A B;
    try discriminate A;try discriminate B.
  - reflexivity.
  - injection A as ->. exfalso. apply Fresh. exact (nth_error_In _ j B).
  - injection B as ->. exfalso. apply Fresh. exact (nth_error_In _ i A).
  - exact (f_equal S (IH _ _ A B)).
Qed.

Theorem place_unique_index : forall m place t i j a b,
  linked_tree m place 0 t -> nth_error (cells t) i = Some a ->
  nth_error (cells t) j = Some b -> place a = place b -> i = j.
Proof.
  intros * T A B Eq. pose proof (order_index place _ _ _ A) as H. rewrite Eq in H.
  exact (unique_index _ _ _ _ (linked_distinct _ _ _ T) H (order_index place _ _ _ B)).
Qed.

Theorem linked_injective : forall m place t a b, linked_tree m place 0 t ->
  In a (cells t) -> In b (cells t) -> place a = place b -> a = b.
Proof.
  intros * T A B E. apply In_nth_error in A as [i A]. apply In_nth_error in B as [j B].
  rewrite (place_unique_index _ _ _ _ _ _ _ T A B E) in A. rewrite A in B. now injection B.
Qed.

Theorem address_source : forall m place t p,
  linked_tree m place 0 t -> In p (tree_order place t) ->
  exists! a, In a (cells t) /\ place a = p.
Proof.
  intros * T I. unfold tree_order in I. apply in_map_iff in I as (a & E & A).
  exists a. split;[exact (conj A E)|]. intros b [B Eq].
  exact (linked_injective _ _ _ _ _ T A B (eq_trans E (eq_sym Eq))).
Qed.

Theorem scan_index : forall m place t (r : bank) limit fuel xs i,
  linked_tree m place 0 t -> r 2 = tree_root place t -> (cursor_bound t 3 <= limit)%nat ->
  scan_table m limit fuel r = Some xs ->
  nth_error xs i = option_map place (nth_error (cells t) i).
Proof.
  intros * T Root Bound E. apply (scan_success _ _ _ _ _ _ _ T Root Bound) in E as [_ ->].
  apply nth_error_map.
Qed.

Theorem scan_recovers_cell : forall m place t (r : bank) limit fuel xs a i,
  linked_tree m place 0 t -> r 2 = tree_root place t -> (cursor_bound t 3 <= limit)%nat ->
  scan_table m limit fuel r = Some xs -> In a (cells t) ->
  (nth_error xs i = Some (place a) <-> nth_error (cells t) i = Some a).
Proof.
  intros * T Root Bound Run InA.
  rewrite (scan_index _ _ _ _ _ _ _ i T Root Bound Run).
  destruct (nth_error (cells t) i) as [b|] eqn:E;[|split;discriminate].
  split.
  - injection 1 as Eq. rewrite (linked_injective _ _ _ _ _ T (nth_error_In _ i E) InA Eq).
    reflexivity.
  - injection 1 as ->. reflexivity.
Qed.
