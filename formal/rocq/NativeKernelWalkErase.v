From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
From CppL Require Import NativeKernelWalkDecode.
From CppL Require Import NativeKernelWalkTargets NativeKernelWalkStep.
Import ListNotations.
Local Open Scope Z_scope.

Definition combined (r : bank) := Z.lor (r 1) (r 2).
Definition merged_regs r := put r 1 (combined r).
Definition remove_regs (r : bank) := put (put (merged_regs r) 7 (r 12)) 6 (r 15).

Theorem merge_zero : forall x y, Z.lor x y = 0 <-> x = 0 /\ y = 0.
Proof.
  intros x y. split;[|intros [-> ->];reflexivity].
  intro H. assert (B : forall i, Z.testbit x i = false /\ Z.testbit y i = false).
  { intro i. apply orb_false_iff. rewrite <- Z.lor_spec,H. apply Z.bits_0. }
  split;apply Z.bits_inj';intros i Hi;rewrite Z.bits_0;apply B.
Qed.

Theorem merge_step : forall m r zf,
  walk_steps m 2 (AtInstruction 147 r zf) =
    Some (AtInstruction (if combined r =? 0 then 152 else 163)
       (merged_regs r) (combined r =? 0)).
Proof.
  intros. change
    (Some (AtInstruction (if Bool.eqb (combined r =? 0) false then 163 else 152)
      (merged_regs r) (combined r =? 0)) =
    Some (AtInstruction (if combined r =? 0 then 152 else 163)
      (merged_regs r) (combined r =? 0))).
  destruct (combined r =? 0);reflexivity.
Qed.

Theorem remove_entry : forall m r,
  walk_steps m 3 (AtInstruction 152 (merged_regs r) true) =
    Some (BeforeCall RemoveSymbol 163 (remove_regs r)).
Proof. reflexivity. Qed.

Theorem remove_arguments : forall r,
  remove_regs r 7 = r 12 /\ remove_regs r 6 = r 15 /\
  (forall i, i <> 1 -> i <> 6 -> i <> 7 -> remove_regs r i = r i).
Proof.
  intros. split;[reflexivity|]. split;[reflexivity|].
  intros i A B C. unfold remove_regs,merged_regs,put.
  now rewrite (proj2 (Z.eqb_neq _ _) A),(proj2 (Z.eqb_neq _ _) B),(proj2 (Z.eqb_neq _ _) C).
Qed.

Theorem zero_erases : forall m (r : bank) zf, r 1 = 0 -> r 2 = 0 ->
  walk_steps m 5 (AtInstruction 147 r zf) = Some (BeforeCall RemoveSymbol 163 (remove_regs r)).
Proof.
  intros * X Y. assert (Zero : combined r = 0) by (apply merge_zero;auto).
  change 5%nat with (2+3)%nat. rewrite walk_add,merge_step,Zero. apply remove_entry.
Qed.

Theorem nonzero_advances : forall m (r : bank) zf, r 1 <> 0 \/ r 2 <> 0 ->
  walk_steps m 2 (AtInstruction 147 r zf) = Some (AtInstruction 163 (merged_regs r) false).
Proof.
  intros * NZ. assert (H : combined r <> 0) by (unfold combined;rewrite merge_zero;tauto).
  rewrite merge_step,(proj2 (Z.eqb_neq _ _) H). reflexivity.
Qed.
