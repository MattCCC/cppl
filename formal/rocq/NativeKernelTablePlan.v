From Stdlib Require Import List ZArith Bool Lia Sorting.Sorted.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeKernelOrderedTable
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeKernelSysvEncoding
  NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch NativeKernelWalkRowFrame.
From CppL Require Import NativeKernelTableWords.
Import ListNotations.
Local Open Scope Z_scope.

Definition describe_node (place : nat -> Z) up l a k v h r :=
  NodeSpec (place a) (row_index k) (row_value v)
    (tree_root place l) (tree_root place r) up h.

Fixpoint describe_tree (place : nat -> Z) up t : list node_spec :=
  match t with
  | Leaf => []
  | Branch l a k v h r =>
      describe_tree place (place a) l ++
      describe_node place up l a k v h r :: describe_tree place (place a) r
  end.

Theorem plan_order : forall t place up,
  map slot (describe_tree place up t) = tree_order place t.
Proof.
  induction t as [|l L a k v h r R]; intros;[reflexivity|].
  cbn [describe_tree]. rewrite map_app, tree_order_branch, L.
  cbn [map]. rewrite R. reflexivity.
Qed.

Theorem slot_word : forall p, node_extent p -> word p.
Proof. unfold word, node_extent. intros. lia. Qed.

Theorem planned_root : forall place t, Forall node_extent (tree_order place t) ->
  word (tree_root place t).
Proof.
  intros place t F. destruct t.
  - change (word 0). unfold word, radix. lia.
  - apply slot_word. apply (proj1 (Forall_forall _ _) F).
    apply root_present. discriminate.
Qed.

Theorem plan_legal : forall t place up, balanced t ->
  Forall linear_pair (rows t) -> Forall node_extent (tree_order place t) -> word up ->
  Forall legal_node (describe_tree place up t).
Proof.
  induction t as [|l L a k v h r R]; intros place up B Types Slots Parent;[constructor|].
  pose proof (depth_word _ B) as Height. cbn [depth] in Height.
  destruct B as (Bl & Br & _).
  cbn [rows] in Types. apply Forall_app in Types as [Tl Rest].
  apply Forall_cons_iff in Rest as [Pair Tr].
  rewrite tree_order_branch in Slots. apply Forall_app in Slots as [Sl Tail].
  apply Forall_cons_iff in Tail as [Here Sr].
  pose proof (slot_word _ Here) as Addr.
  cbn [describe_tree]. apply Forall_app. split;[exact (L place _ Bl Tl Sl Addr)|].
  constructor;[|exact (R place _ Br Tr Sr Addr)].
  destruct (pair_projection _ _ Pair) as (_ & _ & Key & Val).
  exact (conj Here (conj Key (conj Val (conj (planned_root _ _ Sl)
    (conj (planned_root _ _ Sr) (conj Parent Height)))))).
Qed.

Definition plan_row d := (VInt (KU 32) (index_bits d), VInt (KI 128) (multiplier d)).

Theorem plan_payload : forall t place up, Forall linear_pair (rows t) ->
  map plan_row (describe_tree place up t) = rows t.
Proof.
  induction t as [|l L a k v h r R]; intros place up Types;[reflexivity|].
  cbn [rows] in Types. apply Forall_app in Types as [Tl Rest].
  apply Forall_cons_iff in Rest as [Pair Tr].
  destruct (pair_projection _ _ Pair) as (K & V & _).
  cbn [describe_tree rows]. rewrite map_app, (L place _ Tl). cbn [map].
  rewrite (R place _ Tr). unfold plan_row at 1. cbn [describe_node index_bits multiplier].
  rewrite <- K, <- V. reflexivity.
Qed.
