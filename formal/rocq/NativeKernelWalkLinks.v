From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeKernelOrderedTable NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
From CppL Require Import NativeKernelWalkDecode.
From CppL Require Import NativeKernelWalkTargets NativeKernelWalkStep.
From CppL Require Import NativeKernelWalkFirst.
Import ListNotations.
Local Open Scope Z_scope.

(* Allocate native addresses to the source interpreter's node cells.
   Link correctness is independent of the order and height invariants. *)
Definition tree_root (place : nat -> Z) t :=
  match t with Leaf => 0 | Branch _ a _ _ _ _ => place a end.

Definition tree_order place t := map (place : nat -> Z) (cells t).
Definition node_extent p := 0 < p /\ p+64 <= radix /\ (16 | p).

Fixpoint linked_tree m (place : nat -> Z) up t : Prop :=
  match t with
  | Leaf => True
  | Branch l a _ _ _ r =>
    node_extent (place a) /\
    node_parent m (place a) = up /\
    node_left m (place a) = tree_root place l /\
    node_right m (place a) = tree_root place r /\
    (l <> Leaf -> tree_root place l <> tree_root place r) /\
    linked_tree m place (place a) l /\ linked_tree m place (place a) r
  end.

Theorem tree_order_branch : forall place l a k v h r,
  tree_order place (Branch l a k v h r) = tree_order place l ++ place a :: tree_order place r.
Proof. unfold tree_order. intros. cbn [cells]. rewrite map_app. reflexivity. Qed.

Theorem order_empty : forall place t, tree_order place t = [] <-> t = Leaf.
Proof.
  intros place [|l a k v h r];[split;reflexivity|]. rewrite tree_order_branch.
  split;[intro E;apply app_eq_nil in E as [_ K];discriminate K|discriminate].
Qed.

Theorem root_present : forall place t, t <> Leaf -> In (tree_root place t) (tree_order place t).
Proof.
  intros place [|l a k v h r] Nonempty;[contradiction|].
  rewrite tree_order_branch. apply in_or_app. right. left. reflexivity.
Qed.

Theorem linked_root : forall m place parent t, linked_tree m place parent t -> t <> Leaf ->
  node_extent (tree_root place t) /\ node_parent m (tree_root place t) = parent.
Proof.
  intros m place parent [|l a k v h r] Links Nonempty;[contradiction|].
  destruct Links as [E [P _]]. exact (conj E P).
Qed.

Theorem linked_nonzero : forall m place up t, linked_tree m place up t ->
  (tree_root place t <> 0 <-> t <> Leaf).
Proof.
  intros * T. split.
  - intros NZ ->. exact (NZ eq_refl).
  - intro N. destruct (linked_root _ _ _ _ T N) as [[Pos _] _]. lia.
Qed.

Theorem linked_offsets : forall p, node_extent p ->
  offset p 32 = p+32 /\ offset p 40 = p+40 /\ offset p 48 = p+48 /\
  0 < p+32 /\ p+56 <= radix.
Proof.
  unfold node_extent,offset. intros. repeat split;try apply Z.mod_small;lia.
Qed.

Theorem linked_children : forall m place up l a k v h r,
  linked_tree m place up (Branch l a k v h r) ->
  (node_left m (place a) = 0 <-> l = Leaf) /\
  (node_right m (place a) = 0 <-> r = Leaf).
Proof.
  intros * (_ & _ & L & R & _ & TL & TR). rewrite L,R.
  pose proof (linked_nonzero _ _ _ _ TL). pose proof (linked_nonzero _ _ _ _ TR).
  destruct l,r;cbn [tree_root] in *;intuition congruence.
Qed.
