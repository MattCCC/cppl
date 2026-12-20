From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeKernelOrderedTable NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeWideMemory NativeKernelWalkLinks NativeKernelWalkDispatch NativeKernelWalkFrame
  NativeKernelWalkRowFrame NativeKernelWalkDecode NativeKernelWalkReplies.
From CppL Require Import NativeKernelWalkStep NativeKernelWalkCheck.
Import ListNotations.
Local Open Scope Z_scope.

Definition saved_registers (r u : bank) :=
  (u 3 =? r 3) && (u 4 =? r 4) && (u 12 =? r 12) &&
  (u 14 =? r 14) && (u 15 =? r 15).

Theorem saved_registers_exact : forall r u, saved_registers r u = true <-> stable_return r u.
Proof.
  intros. unfold saved_registers, stable_return, stable_base.
  rewrite !andb_true_iff, !Z.eqb_eq. tauto.
Qed.

Definition usable_field p :=
  (0 <=? p) && (p + 32 <=? radix) && (p mod 16 =? 0).

Theorem usable_field_exact : forall p, usable_field p = true <-> field_fits p.
Proof.
  intro. unfold usable_field, field_fits.
  rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq, Z.mod_divide by lia. tauto.
Qed.

Definition separated_nodes p place t :=
  forallb (fun q => (p+64 <=? q) || (q+64 <=? p)) (tree_order place t).

Theorem separated_nodes_exact : forall p place t,
  separated_nodes p place t = true <-> apart_tree p place t.
Proof.
  intros. unfold separated_nodes, apart_tree. rewrite forallb_forall, Forall_forall.
  split; intros F q I; specialize (F q I).
  - rewrite orb_true_iff, !Z.leb_le in F. exact F.
  - rewrite orb_true_iff, !Z.leb_le. exact F.
Qed.

Definition service_guard place t req s :=
  saved_registers (request_regs req) (regs s) &&
  frame_check (request_mem req) (mem s) place t &&
  match callee req with
  | InsertSymbol => usable_field (regs s 0) && separated_nodes (regs s 0) place t
  | RemoveSymbol => true
  end.

Theorem service_guard_exact : forall place t req s, data_words (mem s) ->
  (service_guard place t req s = true <-> return_frame place t req s).
Proof.
  intros * W. unfold service_guard, return_frame.
  rewrite !andb_true_iff, saved_registers_exact, frame_check_exact.
  destruct (callee req); [rewrite andb_true_iff, usable_field_exact, separated_nodes_exact|];tauto.
Qed.
