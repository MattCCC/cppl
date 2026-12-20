From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
From CppL Require Import NativeKernelWalkDecode.
From CppL Require Import NativeKernelWalkTargets NativeKernelWalkStep.
From CppL Require Import NativeKernelWalkFirst.
Import ListNotations.
Local Open Scope Z_scope.

Definition parent_regs m (r : bank) := put r 15 (node_parent m (r 1)).
Definition climb_regs m (r : bank) := put (parent_regs m r) 1 (node_parent m (r 1)).

Theorem parent_test : forall m r zf,
  walk_steps m 3 (AtInstruction 192 r zf) =
    Some (AtInstruction (if node_parent m (r 1) =? 0 then 212 else 201)
       (parent_regs m r) (node_parent m (r 1) =? 0)).
Proof.
  intros. change
    (Some (AtInstruction (if Bool.eqb (node_parent m (r 1) =? 0) true then 212 else 201)
      (parent_regs m r) (node_parent m (r 1) =? 0)) =
    Some (AtInstruction (if node_parent m (r 1) =? 0 then 212 else 201)
      (parent_regs m r) (node_parent m (r 1) =? 0))).
  destruct (node_parent m (r 1) =? 0);reflexivity.
Qed.

Theorem climb_test : forall m r zf,
  let test := r 1 =? node_right m (node_parent m (r 1)) in
  walk_steps m 3 (AtInstruction 201 (parent_regs m r) zf) =
    Some (AtInstruction (if test then 192 else 210) (climb_regs m r) test).
Proof.
  intros m r zf test. change
    (Some (AtInstruction (if Bool.eqb test true then 192 else 210) (climb_regs m r) test) =
     Some (AtInstruction (if test then 192 else 210) (climb_regs m r) test)).
  destruct test;reflexivity.
Qed.

Theorem parent_registers : forall m r,
  parent_regs m r 15 = node_parent m (r 1) /\
  (forall i, i <> 15 -> parent_regs m r i = r i).
Proof.
  intros. split;[reflexivity|]. intros i A. unfold parent_regs,put.
  now rewrite (proj2 (Z.eqb_neq _ _) A).
Qed.

Theorem climb_registers : forall m r,
  climb_regs m r 15 = node_parent m (r 1) /\ climb_regs m r 1 = node_parent m (r 1) /\
  (forall i, i <> 1 -> i <> 15 -> climb_regs m r i = r i).
Proof.
  intros. split;[reflexivity|]. split;[reflexivity|]. intros i A B.
  unfold climb_regs,parent_regs,put. now rewrite (proj2 (Z.eqb_neq _ _) A),(proj2 (Z.eqb_neq _ _) B).
Qed.

Theorem no_parent : forall m r zf, node_parent m (r 1) = 0 ->
  walk_steps m 3 (AtInstruction 192 r zf) = Some (AtInstruction 212 (parent_regs m r) true).
Proof. intros * Zero. rewrite parent_test,Zero. reflexivity. Qed.

Theorem parent_exists : forall m r zf, node_parent m (r 1) <> 0 ->
  walk_steps m 3 (AtInstruction 192 r zf) = Some (AtInstruction 201 (parent_regs m r) false).
Proof. intros * NZ. rewrite parent_test,(proj2 (Z.eqb_neq _ _) NZ). reflexivity. Qed.

Theorem climb_from_right : forall m r zf, node_parent m (r 1) <> 0 ->
  r 1 = node_right m (node_parent m (r 1)) ->
  walk_steps m 6 (AtInstruction 192 r zf) = Some (AtInstruction 192 (climb_regs m r) true).
Proof.
  intros * NZ Right. refine (walk_join _ 3 3 _ _ _ (parent_exists m r zf NZ) _).
  rewrite climb_test,(proj2 (Z.eqb_eq _ _) Right). reflexivity.
Qed.

Theorem climb_from_left : forall m r zf, node_parent m (r 1) <> 0 ->
  r 1 <> node_right m (node_parent m (r 1)) ->
  walk_steps m 7 (AtInstruction 192 r zf) = Some (AtInstruction 104 (climb_regs m r) false).
Proof.
  intros * NZ Left. refine (walk_join _ 3 4 _ _ _ (parent_exists m r zf NZ) _).
  change 4%nat with (3+1)%nat. rewrite walk_add,climb_test,(proj2 (Z.eqb_neq _ _) Left).
  reflexivity.
Qed.
