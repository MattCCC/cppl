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
From CppL Require Import NativeKernelWalkChain.
Import ListNotations.
Local Open Scope Z_scope.

Definition cursor_bound t k := (6 * levels t + 4 + k)%nat.

Theorem budget_left : forall l a key val h r k, (3 <= k)%nat ->
  (cursor_bound l 7 <= cursor_bound (Branch l a key val h r) k)%nat.
Proof. unfold cursor_bound. intros. cbn [levels]. lia. Qed.

Theorem budget_right : forall l a key val h r k,
  (cursor_bound r (6+k) <= cursor_bound (Branch l a key val h r) k)%nat.
Proof. unfold cursor_bound. intros. cbn [levels]. lia. Qed.

Theorem node_advance : forall m place p t after k,
  linked_tree m place p t -> node_right m p = tree_root place t ->
  escapes m p after k -> follows m p (next_node (tree_order place t) after) (cursor_bound t k).
Proof.
  intros * T Right Exit.
  destruct (Z.eq_dec (tree_root place t) 0) as [Z0|NZ].
  - assert (Empty : t = Leaf).
    { destruct t;[reflexivity|]. exfalso. apply (proj2 (linked_nonzero _ _ _ _ T));[discriminate|exact Z0]. }
    subst t. exact (follow_climb _ _ _ _ Right Exit).
  - pose proof (proj1 (linked_nonzero _ _ _ _ T) NZ) as N.
    intros reg zf Start. refine (reaches_more _ _ _ _ _ _ _
      (follow_subtree m place p t after T N Right reg zf Start) _).
    unfold cursor_bound. pose proof (height_bounded t). pose proof (height_positive _ N). lia.
Qed.

Theorem subtree_order : forall m place up t,
  linked_tree m place up t -> forall after k, (3<=k)%nat ->
  (t <> Leaf -> escapes m (tree_root place t) after k) ->
  successive m (cursor_bound t k) (tree_order place t) after.
Proof.
  intros m place up t. revert up.
  induction t as [|l Left a key val h r Right];intros up T after k K Exit;[exact I|].
  assert (Root : escapes m (place a) after k) by (apply Exit;discriminate).
  destruct T as ([Pos Bounds] & Parent & L & R & Diff & TL & TR).
  assert (NZ : place a <> 0) by lia.
  rewrite tree_order_branch,successive_append. split.
  - refine (successive_more _ _ _ _ _ (Left _ TL (Some (place a)) 7%nat ltac:(lia) _) _).
    + intro N. refine (escape_left _ _ _ (proj2 (linked_root _ _ _ _ TL N)) NZ _).
      rewrite R. exact (Diff N).
    + now apply budget_left.
  - split.
    + intros reg zf Start. refine (reaches_more _ _ _ _ _ _ _
        (node_advance _ _ _ _ _ _ TR R Root reg zf Start) _).
      unfold cursor_bound. cbn [levels]. lia.
    + refine (successive_more _ _ _ _ _ (Right _ TR after (6+k)%nat ltac:(lia) _) _).
      * intro N. exact (escape_right _ _ _ _ _ (proj2 (linked_root _ _ _ _ TR N)) NZ
          (eq_sym R) Root).
      * apply budget_right.
Qed.

Theorem ordered_traversal : forall m place t, linked_tree m place 0 t ->
  successive m (cursor_bound t 3) (tree_order place t) None.
Proof.
  intros * T. apply (subtree_order _ _ _ _ T None 3%nat ltac:(lia)).
  intro N. exact (escape_root _ _ (proj2 (linked_root _ _ _ _ T N))).
Qed.
