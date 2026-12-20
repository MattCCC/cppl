From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeKernelOrderedTable NativeCxxValue NativeCxxInteger NativeCxxRepresentation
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
Import ListNotations.
Local Open Scope Z_scope.

Definition next_node (rest : list Z) after :=
  match rest with [] => after | p::_ => Some p end.

Fixpoint successive m limit xs after :=
  match xs with
  | [] => True
  | p::rest => follows m p (next_node rest after) limit /\ successive m limit rest after
  end.

Theorem successive_more : forall m a b xs after, successive m a xs after ->
  (a<=b)%nat -> successive m b xs after.
Proof.
  intros m a b xs after. induction xs as [|p tail IH];[intros;exact I|].
  intros [H T] Le. split;[|exact (IH T Le)].
  intros r zf Start. exact (reaches_more _ _ _ _ _ _ _ (H r zf Start) Le).
Qed.

Theorem successive_append : forall m limit xs ys after,
  successive m limit (xs++ys) after <->
  successive m limit xs (next_node ys after) /\ successive m limit ys after.
Proof.
  intros m limit xs ys after. induction xs as [|p tail IH];[cbn;tauto|].
  cbn [app successive]. rewrite IH.
  assert (Head : next_node (tail++ys) after = next_node tail (next_node ys after)).
  { destruct tail;reflexivity. }
  rewrite Head. tauto.
Qed.

Theorem successive_pair : forall m limit xs after i p q,
  successive m limit xs after ->
  nth_error xs i = Some p -> nth_error xs (S i) = Some q -> follows m p (Some q) limit.
Proof.
  intros m limit xs after i. revert xs. induction i;intros [|a rest] p q H X Y;
    try discriminate X.
  - destruct rest as [|b tail];[discriminate Y|]. injection X as <-. injection Y as <-. exact (proj1 H).
  - exact (IHi _ _ _ (proj2 H) X Y).
Qed.

Theorem successive_final : forall m limit xs after i p,
  successive m limit xs after ->
  nth_error xs i = Some p -> nth_error xs (S i) = None -> follows m p after limit.
Proof.
  intros m limit xs after i. revert xs. induction i;intros [|a rest] p H X Y;
    try discriminate X.
  - destruct rest;[|discriminate Y]. injection X as <-. exact (proj1 H).
  - exact (IHi _ _ (proj2 H) X Y).
Qed.

Theorem follow_subtree : forall m place p t after,
  linked_tree m place p t -> t <> Leaf -> node_right m p = tree_root place t ->
  follows m p (next_node (tree_order place t) after) (5+(4*left_height t+1)).
Proof.
  intros * T N Right r zf Start.
  destruct (right_minimum _ _ _ _ T N Right r zf Start) as (u & Run & Hit & Keep).
  destruct (minimum_first place t N) as (rest & Head). rewrite Head.
  exists (5+(4*left_height t+1))%nat,u,true. split;[lia|].
  exact (conj Run (conj Hit Keep)).
Qed.
