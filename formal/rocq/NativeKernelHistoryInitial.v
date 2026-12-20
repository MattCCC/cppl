(* The empty initial store needs only a lower bound on all live
   addresses. With clock zero the stacked invariant is exact. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs.
From CppL Require Import NativeKernelBoundaryKeys.
From CppL Require Import NativeKernelRootRewrite NativeKernelLinkedCells.
From CppL Require Import NativeKernelFreshExtension NativeKernelCellRestore.
From CppL Require Import NativeKernelHistoryBoundary.
Import ListNotations.
Local Open Scope nat_scope.

Theorem old_part_empty : forall clock M, old_part clock M = [] <->
  Forall (fun e => clock <= fst e) M.
Proof.
  intros clock M. rewrite Forall_forall. split.
  - intros Empty x Hit. destruct (le_dec clock (fst x));[assumption|].
    assert (Member : In x (old_part clock M)).
    { apply filter_In. split;[exact Hit|]. apply Nat.ltb_lt. lia. }
    now rewrite Empty in Member.
  - intros All. destruct (old_part clock M) as [|x rest] eqn:Step;[reflexivity|].
    assert (Member : In x (old_part clock M)) by (rewrite Step;now left).
    apply filter_In in Member as [Hit Low]. apply Nat.ltb_lt in Low. specialize (All _ Hit). lia.
Qed.

Theorem initial_boundary_exact : forall n t, check_boundary (State [] n) t = true <->
  live t /\ n <= next t /\ Forall (fun e => n <= fst e) (memory t).
Proof.
  intros n t. rewrite boundary_parts,<- old_part_empty.
  assert (Kept : kept_part (State [] n) t = []).
  { unfold kept_part. cbn [memory]. apply skipn_nil. }
  rewrite Kept. unfold inherited. cbn [next].
  split; intros [Live [Clock Linked]]; split;[exact Live| |exact Live|]; split;try assumption.
  - inversion Linked. reflexivity.
  - rewrite Linked. constructor.
Qed.

Theorem empty_origin_history : forall (E : platform) n t,
  history (State [] n) t <->
  live t /\ n <= next t /\ Forall (fun e => n <= fst e) (memory t).
Proof.
  intros E n t. rewrite <- (boundary_history E (State [] n) t I). apply initial_boundary_exact.
Qed.

Theorem zero_boundary : forall t, check_boundary (State [] 0) t = true <-> live t.
Proof.
  intros. rewrite initial_boundary_exact. split; [tauto|]. intro Live.
  split; [exact Live|]. split;[lia|]. apply Forall_forall. intros x _. lia.
Qed.

Theorem history_from_zero : forall (E : platform) t, live t -> history (State [] 0) t.
Proof.
  intros E t Live. apply (proj1 (boundary_history E (State [] 0) t I)). now apply zero_boundary.
Qed.

Theorem empty_history_iff : forall (E : platform) t,
  (exists n, history (State [] n) t) <-> live t.
Proof.
  intros E t. split.
  - intros [n Past]. exact (proj1 (caller_clock _ _ Past)).
  - intro Live. exists 0. exact (history_from_zero E _ Live).
Qed.

Theorem initial_clock_lower : forall (E : platform) n t, history (State [] n) t ->
  forall m, m <= n -> history (State [] m) t.
Proof.
  intros E n t Past m Le. rewrite (empty_origin_history E) in Past |- *.
  destruct Past as (Live & Clock & Addresses). split; [exact Live|]. split; [lia|].
  rewrite Forall_forall in *. intros x Hit. specialize (Addresses _ Hit). lia.
Qed.

Theorem initial_script : forall E t, live t ->
  check_history (State [] 0) (construct_fresh E 0 (next t) (memory t)) t = true.
Proof.
  intros E [M n] Live. apply check_history_exact. cbn [next memory].
  assert (Lower : Forall (fun e => 0 <= fst e) M) by (apply Forall_forall;intros;lia).
  exact (eq_trans (construct_fresh_exact E 0 M n [] (Nat.le_0_l n) Live Lower)
    ltac:(now rewrite app_nil_r)).
Qed.

Theorem boundary_transitive : forall (E : platform) s t u,
  live s -> check_boundary s t = true -> check_boundary t u = true -> check_boundary s u = true.
Proof.
  intros E s t u Live A B. pose proof (proj1 (proj1 (boundary_parts _ _) A)) as Next.
  apply (proj1 (boundary_history E _ _ Live)) in A.
  apply (proj1 (boundary_history E _ _ Next)) in B.
  apply history_boundary; [exact Live|]. apply replay_caller_exact in B as [ops Run].
  exact (replay_caller_follow _ _ _ Run _ A).
Qed.
