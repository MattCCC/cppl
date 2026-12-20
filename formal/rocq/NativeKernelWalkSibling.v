From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
From CppL Require Import NativeKernelWalkDecode.
From CppL Require Import NativeKernelWalkTargets NativeKernelWalkStep.
From CppL Require Import NativeKernelWalkFirst.
Import ListNotations.
Local Open Scope Z_scope.

Definition sibling_regs m (r : bank) :=
  put (put r 0 (node_right m (r 15))) 1 (r 15).
Definition descent_regs m (r : bank) :=
  put (put r 15 (r 0)) 0 (node_left m (r 0)).

Theorem sibling_test : forall m r zf,
  walk_steps m 4 (AtInstruction 163 r zf) =
    Some (AtInstruction (if node_right m (r 15) =? 0 then 192 else 175)
       (sibling_regs m r) (node_right m (r 15) =? 0)).
Proof.
  intros. change
    (Some (AtInstruction (if Bool.eqb (node_right m (r 15) =? 0) true then 192 else 175)
      (sibling_regs m r) (node_right m (r 15) =? 0)) =
    Some (AtInstruction (if node_right m (r 15) =? 0 then 192 else 175)
      (sibling_regs m r) (node_right m (r 15) =? 0))).
  destruct (node_right m (r 15) =? 0);reflexivity.
Qed.

Theorem sibling_registers : forall m r,
  sibling_regs m r 0 = node_right m (r 15) /\ sibling_regs m r 1 = r 15 /\
  (forall i, i <> 0 -> i <> 1 -> sibling_regs m r i = r i).
Proof.
  intros. split;[reflexivity|]. split;[reflexivity|]. intros i A B.
  unfold sibling_regs,put. now rewrite (proj2 (Z.eqb_neq _ _) A),(proj2 (Z.eqb_neq _ _) B).
Qed.

Theorem no_sibling : forall m r zf, node_right m (r 15) = 0 ->
  walk_steps m 4 (AtInstruction 163 r zf) = Some (AtInstruction 192 (sibling_regs m r) true).
Proof. intros * Zero. rewrite sibling_test,Zero. reflexivity. Qed.

Theorem right_subtree : forall m r zf, node_right m (r 15) <> 0 ->
  walk_steps m 5 (AtInstruction 163 r zf) = Some (AtInstruction 176 (sibling_regs m r) false).
Proof.
  intros * NZ. change 5%nat with (4+1)%nat.
  rewrite walk_add,sibling_test,(proj2 (Z.eqb_neq _ _) NZ). reflexivity.
Qed.

Theorem descent_test : forall m r zf,
  walk_steps m 4 (AtInstruction 176 r zf) =
    Some (AtInstruction (if node_left m (r 0) =? 0 then 188 else 176)
       (descent_regs m r) (node_left m (r 0) =? 0)).
Proof.
  intros. change
    (Some (AtInstruction (if Bool.eqb (node_left m (r 0) =? 0) false then 176 else 188)
      (descent_regs m r) (node_left m (r 0) =? 0)) =
    Some (AtInstruction (if node_left m (r 0) =? 0 then 188 else 176)
      (descent_regs m r) (node_left m (r 0) =? 0))).
  destruct (node_left m (r 0) =? 0);reflexivity.
Qed.

Theorem descent_registers : forall m r,
  descent_regs m r 15 = r 0 /\ descent_regs m r 0 = node_left m (r 0) /\
  (forall i, i <> 0 -> i <> 15 -> descent_regs m r i = r i).
Proof.
  intros. split;[reflexivity|]. split;[reflexivity|]. intros i A B.
  unfold descent_regs,put. now rewrite (proj2 (Z.eqb_neq _ _) A),(proj2 (Z.eqb_neq _ _) B).
Qed.

Theorem descent_leaf : forall m r zf, node_left m (r 0) = 0 ->
  walk_steps m 5 (AtInstruction 176 r zf) = Some (AtInstruction 104 (descent_regs m r) true).
Proof.
  intros * Zero. change 5%nat with (4+1)%nat. rewrite walk_add,descent_test,Zero. reflexivity.
Qed.

Theorem descent_link : forall m r zf, node_left m (r 0) <> 0 ->
  walk_steps m 4 (AtInstruction 176 r zf) = Some (AtInstruction 176 (descent_regs m r) false).
Proof. intros * NZ. rewrite descent_test,(proj2 (Z.eqb_neq _ _) NZ). reflexivity. Qed.
