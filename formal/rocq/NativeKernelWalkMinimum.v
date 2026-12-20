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
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint left_height t :=
  match t with Leaf => O | Branch l _ _ _ _ _ => S (left_height l) end.

Fixpoint minimum_node (place : nat -> Z) t :=
  match t with
  | Leaf => 0
  | Branch l a _ _ _ _ => match l with Leaf => place a | _ => minimum_node place l end
  end.

Theorem height_bounded : forall t, (left_height t <= levels t)%nat.
Proof. induction t;cbn [left_height levels];lia. Qed.

Theorem height_positive : forall t, t <> Leaf -> (0 < left_height t)%nat.
Proof. intros [];[contradiction|cbn [left_height];lia]. Qed.

Theorem minimum_left : forall place l a k v h r, l <> Leaf ->
  minimum_node place (Branch l a k v h r) = minimum_node place l.
Proof. intros * Nonempty. destruct l;[contradiction|reflexivity]. Qed.

Theorem minimum_first : forall place t, t <> Leaf ->
  exists rest, tree_order place t = minimum_node place t :: rest.
Proof.
  intros place t. induction t as [|l Left a k v h r Right];intro N;[contradiction|].
  rewrite tree_order_branch. destruct (Nat.eq_dec (left_height l) 0) as [E|E].
  - assert (L : l = Leaf) by (destruct l;[reflexivity|discriminate E]).
    subst l. exists (tree_order place r). reflexivity.
  - assert (L : l <> Leaf) by (intros ->;exact (E eq_refl)).
    destruct (Left L) as [rest H]. rewrite H,(minimum_left _ _ _ _ _ _ _ L).
    exists (rest ++ place a :: tree_order place r). reflexivity.
Qed.

Theorem minimum_nonzero : forall m place up t, linked_tree m place up t -> t <> Leaf ->
  node_extent (minimum_node place t).
Proof.
  intros m place up t. revert up. induction t as [|l Left a k v h r Right];
    intros up Links N;[contradiction|].
  destruct Links as (Ext & _ & _ & _ & _ & L & R).
  destruct l;[exact Ext|]. exact (Left _ L ltac:(discriminate)).
Qed.

Theorem first_depth : forall m place up t,
  linked_tree m place up t -> t <> Leaf -> forall (r : bank) zf, r 2 = tree_root place t ->
  exists u, ticks m (5 * left_height t) (AtInstruction 89 r zf) =
    Some (AtInstruction 104 u true) /\ u 15 = minimum_node place t /\
    cursor_keeps (put r 12 (r 4)) u.
Proof.
  intros m place up t. revert up. induction t as [|l Left a k v h right Right];
    intros up Links N r zf Start;[contradiction|].
  destruct Links as (Ext & _ & Link & _ & _ & L & _).
  assert (Child : node_left m (r 2) = tree_root place l) by (rewrite Start;exact Link).
  destruct (Z.eq_dec (tree_root place l) 0) as [Zero|NZ].
  - assert (Empty : l = Leaf).
    { destruct l;[reflexivity|]. exfalso. apply (proj2 (linked_nonzero _ _ _ _ L));[discriminate|exact Zero]. }
    subst l. exists (put (first_regs m r) 12 (r 4)). split.
    + exact (ticks_extend _ _ _ _ (first_leaf m r zf (eq_trans Child Zero))).
    + split;[exact Start|]. pose proof (seed_stack _ _ (cursor_first m r)) as K.
      exact K.
  - pose proof (proj1 (linked_nonzero _ _ _ _ L) NZ) as NotEmpty.
    assert (More : node_left m (r 2) <> 0) by (rewrite Child;exact NZ).
    destruct (Left _ L NotEmpty (first_regs m r) false Child) as (u & T & Hit & K).
    exists u. split.
    + replace (5 * left_height (Branch l a k v h right))%nat with (5 + 5 * left_height l)%nat
        by (cbn [left_height];lia).
      exact (ticks_join _ _ _ _ _ _ (first_loop m r zf More) T).
    + rewrite (minimum_left _ _ _ _ _ _ _ NotEmpty).
      exact (conj Hit (cursor_transitive _ _ _ (seed_stack _ _ (cursor_first m r)) K)).
Qed.
