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
Import ListNotations.
Local Open Scope Z_scope.

Theorem order_index : forall place t i a, nth_error (cells t) i = Some a ->
  nth_error (tree_order place t) i = Some (place a).
Proof. intros. unfold tree_order. now rewrite nth_error_map,H. Qed.

Theorem order_rows_length : forall place t,
  length (tree_order place t) = length (rows t).
Proof. intros. unfold tree_order. now rewrite List.length_map,cells_length. Qed.

Theorem next_cell : forall m place t i a b, linked_tree m place 0 t ->
  nth_error (cells t) i = Some a -> nth_error (cells t) (S i) = Some b ->
  follows m (place a) (Some (place b)) (cursor_bound t 3).
Proof.
  intros * T A B. exact (successive_pair _ _ _ _ _ _ _ (ordered_traversal _ _ _ T)
    (order_index place _ _ _ A) (order_index place _ _ _ B)).
Qed.

Theorem final_cell : forall m place t i a, linked_tree m place 0 t ->
  nth_error (cells t) i = Some a -> nth_error (cells t) (S i) = None ->
  follows m (place a) None (cursor_bound t 3).
Proof.
  intros * T A End. apply (successive_final _ _ _ _ _ _ (ordered_traversal _ _ _ T)
    (order_index place _ _ _ A)).
  unfold tree_order. now rewrite nth_error_map,End.
Qed.

Theorem indexed_cell : forall m place t i a, linked_tree m place 0 t ->
  nth_error (cells t) i = Some a ->
  follows m (place a) (option_map place (nth_error (cells t) (S i))) (cursor_bound t 3).
Proof.
  intros * T A. destruct (nth_error (cells t) (S i)) as [b|] eqn:Next.
  - exact (next_cell _ _ _ _ _ _ T A Next).
  - exact (final_cell _ _ _ _ _ T A Next).
Qed.

Theorem indexed_row : forall m place t M i row, linked_tree m place 0 t ->
  nodes_in M None t -> nth_error (rows t) i = Some row ->
  exists a, nth_error (cells t) i = Some a /\
    fetch M (member (at_cell a) s_row) = Some (VPair (fst row) (snd row)) /\
    follows m (place a) (option_map place (nth_error (cells t) (S i))) (cursor_bound t 3).
Proof.
  intros * T N Row. destruct (nth_error (cells t) i) as [a|] eqn:A.
  - destruct (node_row _ _ _ _ _ N A) as (g & pair & H & F & _).
    rewrite Row in H. injection H as <-. exists a.
    exact (conj eq_refl (conj F (indexed_cell _ _ _ _ _ T A))).
  - apply nth_error_None in A. rewrite cells_length in A.
    apply nth_error_None in A. rewrite Row in A. discriminate A.
Qed.
