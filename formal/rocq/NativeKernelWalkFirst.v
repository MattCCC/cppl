From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
From CppL Require Import NativeKernelWalkDecode.
From CppL Require Import NativeKernelWalkTargets NativeKernelWalkStep.
Import ListNotations.
Local Open Scope Z_scope.

Definition node_left (m : bank) p := m (offset p 32).
Definition node_right (m : bank) p := m (offset p 40).
Definition node_parent (m : bank) p := m (offset p 48).
Definition first_regs m (r : bank) :=
  put (put r 15 (r 2)) 2 (node_left m (r 2)).

Theorem first_path : forall m r zf,
  walk_steps m 4 (AtInstruction 89 r zf) =
    Some (AtInstruction (if node_left m (r 2) =? 0 then 101 else 80)
       (first_regs m r) (node_left m (r 2) =? 0)).
Proof.
  intros. change
    (Some (AtInstruction (if Bool.eqb (node_left m (r 2) =? 0) false then 80 else 101)
      (first_regs m r) (node_left m (r 2) =? 0)) =
    Some (AtInstruction (if node_left m (r 2) =? 0 then 101 else 80)
       (first_regs m r) (node_left m (r 2) =? 0))).
  destruct (node_left m (r 2) =? 0);reflexivity.
Qed.

Theorem first_regs_exact : forall m r,
  first_regs m r 15 = r 2 /\ first_regs m r 2 = node_left m (r 2) /\
  (forall i, i <> 2 -> i <> 15 -> first_regs m r i = r i).
Proof.
  intros. split;[reflexivity|]. split;[reflexivity|]. intros i A B.
  unfold first_regs,put. now rewrite (proj2 (Z.eqb_neq _ _) A),(proj2 (Z.eqb_neq _ _) B).
Qed.

Theorem first_leaf : forall m r zf, node_left m (r 2) = 0 ->
  walk_steps m 5 (AtInstruction 89 r zf) =
    Some (AtInstruction 104 (put (first_regs m r) 12 (r 4)) true).
Proof.
  intros * Zero. change 5%nat with (4+1)%nat. rewrite walk_add,first_path,Zero. reflexivity.
Qed.

Theorem first_link : forall m r zf, node_left m (r 2) <> 0 ->
  walk_steps m 4 (AtInstruction 89 r zf) = Some (AtInstruction 80 (first_regs m r) false).
Proof. intros * NZ. rewrite first_path,(proj2 (Z.eqb_neq _ _) NZ). reflexivity. Qed.

Theorem first_reenters : forall m r c o, node_left m (r 2) <> 0 ->
  branch_at 80 (Cpu (first_regs m r) m c o) = Some (Cpu (first_regs m r) m false false,89).
Proof.
  intros * NZ. rewrite decode_reentry,(proj1 (proj2 (first_regs_exact m r))),
    (proj2 (Z.eqb_neq _ _) NZ). reflexivity.
Qed.

Definition insert_regs (r : bank) := put (put (put r 7 (r 12)) 6 0) 2 (r 15).
Theorem insert_entry : forall m r zf,
  walk_steps m 4 (AtInstruction 104 r zf) = Some (BeforeCall InsertSymbol 117 (insert_regs r)).
Proof. reflexivity. Qed.

Theorem insert_arguments : forall r,
  insert_regs r 7 = r 12 /\ insert_regs r 6 = 0 /\ insert_regs r 2 = r 15 /\
  (forall i, i <> 7 -> i <> 6 -> i <> 2 -> insert_regs r i = r i).
Proof.
  intros. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  intros i A B C. unfold insert_regs,put.
  now rewrite (proj2 (Z.eqb_neq _ _) A),(proj2 (Z.eqb_neq _ _) B),(proj2 (Z.eqb_neq _ _) C).
Qed.
