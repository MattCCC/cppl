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
Import ListNotations.
Local Open Scope Z_scope.

Theorem minimum_source : forall place t, t <> Leaf ->
  option_map place (leftmost t) = Some (minimum_node place t).
Proof.
  intros * N. destruct (minimum_first place t N) as (rest & Head).
  rewrite leftmost_first,<- nth_error_map. unfold tree_order in Head. rewrite Head. reflexivity.
Qed.

Theorem descent_depth : forall m place up t,
  linked_tree m place up t -> t <> Leaf -> forall (r : bank) zf, r 0 = tree_root place t ->
  exists u, ticks m (4 * left_height t + 1) (AtInstruction 176 r zf) =
    Some (AtInstruction 104 u true) /\ u 15 = minimum_node place t /\ cursor_keeps r u.
Proof.
  intros m place up t. revert up. induction t as [|l Left a k v h right Right];
    intros up Links N r zf Start;[contradiction|].
  destruct Links as (Ext & _ & Link & _ & _ & L & _).
  assert (Child : node_left m (r 0) = tree_root place l) by (rewrite Start;exact Link).
  destruct (Z.eq_dec (tree_root place l) 0) as [Zero|NZ].
  - assert (Empty : l = Leaf).
    { destruct l;[reflexivity|]. exfalso. apply (proj2 (linked_nonzero _ _ _ _ L));[discriminate|exact Zero]. }
    subst l. exists (descent_regs m r). split.
    + exact (ticks_extend _ _ _ _ (descent_leaf m r zf (eq_trans Child Zero))).
    + exact (conj Start (cursor_descent m r)).
  - pose proof (proj1 (linked_nonzero _ _ _ _ L) NZ) as NotEmpty.
    assert (More : node_left m (r 0) <> 0) by (rewrite Child;exact NZ).
    destruct (Left _ L NotEmpty (descent_regs m r) false Child) as (u & T & Hit & K).
    exists u. split.
    + replace (4 * left_height (Branch l a k v h right) + 1)%nat
        with (4 + (4 * left_height l + 1))%nat by (cbn [left_height];lia).
      exact (ticks_chain _ _ _ _ _ _ (descent_link m r zf More) T).
    + rewrite (minimum_left _ _ _ _ _ _ _ NotEmpty).
      exact (conj Hit (cursor_transitive _ _ _ (cursor_descent m r) K)).
Qed.

Theorem right_minimum : forall m place p t, linked_tree m place p t -> t <> Leaf ->
  node_right m p = tree_root place t -> forall (r : bank) zf, r 15 = p ->
  exists u, ticks m (5 + (4 * left_height t + 1)) (AtInstruction 163 r zf) =
    Some (AtInstruction 104 u true) /\ u 15 = minimum_node place t /\ cursor_keeps r u.
Proof.
  intros * T N Right r zf Start.
  assert (Child : node_right m (r 15) = tree_root place t) by now rewrite Start.
  assert (More : node_right m (r 15) <> 0) by (rewrite Child;exact (proj2 (linked_nonzero _ _ _ _ T) N)).
  destruct (descent_depth _ _ _ _ T N (sibling_regs m r) false Child) as (u & D & Hit & K).
  exists u. exact (conj (ticks_chain _ _ _ _ _ _ (right_subtree m r zf More) D)
    (conj Hit (cursor_transitive _ _ _ (cursor_sibling m r) K))).
Qed.

Theorem insert_minimum : forall m place up t,
  linked_tree m place up t -> t <> Leaf -> forall (r : bank) zf, r 2 = tree_root place t ->
  exists u, ticks m (5 * left_height t + 4) (AtInstruction 89 r zf) =
    Some (BeforeCall InsertSymbol 117 u) /\
    u 7 = r 4 /\ u 6 = 0 /\ u 2 = minimum_node place t /\ u 15 = minimum_node place t.
Proof.
  intros * T N r zf Start.
  destruct (first_depth _ _ _ _ T N r zf Start) as [u [Run [Hit Keep]]].
  exists (insert_regs u). split.
  - exact (ticks_join _ _ _ _ _ _ Run (ticks_extend _ _ _ _ (insert_entry m u true))).
  - split;[exact (Keep 12 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))|].
    exact (conj eq_refl (conj Hit Hit)).
Qed.
