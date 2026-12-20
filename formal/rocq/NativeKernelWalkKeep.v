From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
From CppL Require Import NativeKernelWalkDecode.
From CppL Require Import NativeKernelWalkTargets NativeKernelWalkStep.
From CppL Require Import NativeKernelWalkFirst.
From CppL Require Import NativeKernelWalkErase NativeKernelWalkSibling NativeKernelWalkParent.
From CppL Require Import NativeKernelWalkClock.
Import ListNotations.
Local Open Scope Z_scope.

(* RDI and RSI are set up separately at call boundaries. Keep the
   builder frame, callee-saved registers and all other unused slots. *)
Definition cursor_keeps (r t : bank) :=
  forall i, i <> 0 -> i <> 1 -> i <> 2 -> i <> 15 -> t i = r i.

Theorem cursor_transitive : forall r t u, cursor_keeps r t -> cursor_keeps t u -> cursor_keeps r u.
Proof.
  unfold cursor_keeps. intros * A B i X Y Z W.
  exact (eq_trans (B i X Y Z W) (A i X Y Z W)).
Qed.

Theorem cursor_registers : forall r t, cursor_keeps r t ->
  t 3 = r 3 /\ t 4 = r 4 /\ t 5 = r 5 /\ t 12 = r 12 /\ t 13 = r 13 /\ t 14 = r 14.
Proof. unfold cursor_keeps. intros * K. repeat split;apply K;lia. Qed.

Theorem cursor_first : forall m r, cursor_keeps r (first_regs m r).
Proof. intros m r i A B C D. exact (proj2 (proj2 (first_regs_exact m r)) _ C D). Qed.

Theorem cursor_sibling : forall m r, cursor_keeps r (sibling_regs m r).
Proof. intros m r i A B C D. exact (proj2 (proj2 (sibling_registers m r)) _ A B). Qed.

Theorem cursor_descent : forall m r, cursor_keeps r (descent_regs m r).
Proof. intros m r i A B C D. exact (proj2 (proj2 (descent_registers m r)) _ A D). Qed.

Theorem cursor_parent : forall m r, cursor_keeps r (parent_regs m r).
Proof. intros m r i A B C D. exact (proj2 (parent_registers m r) _ D). Qed.

Theorem cursor_climb : forall m r, cursor_keeps r (climb_regs m r).
Proof. intros m r i A B C D. exact (proj2 (proj2 (climb_registers m r)) _ B D). Qed.

Theorem seed_stack : forall r t, cursor_keeps r t ->
  cursor_keeps (put r 12 (r 4)) (put t 12 (t 4)).
Proof.
  intros * K i A B C D. unfold put. destruct (i =? 12).
  - exact (proj1 (proj2 (cursor_registers _ _ K))).
  - exact (K i A B C D).
Qed.
