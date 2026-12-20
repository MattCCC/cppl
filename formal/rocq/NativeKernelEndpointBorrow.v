(* The endpoints decide whether an initially current borrow expired,
   even when the intervening edit program is unavailable. *)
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
From CppL Require Import NativeKernelHistoryInitial.
From CppL Require Import NativeKernelStoreBoundary NativeKernelCallerExpiry NativeKernelBorrowWindow.
Import ListNotations.
Local Open Scope nat_scope.

Definition current_at s p :=
  match lookup (root p) (memory s) with
  | None => false
  | Some c => current p c
  end.

Theorem current_at_exact : forall s p, current_at s p = true <->
  exists c, lookup (root p) (memory s) = Some c /\ current p c = true.
Proof.
  intros s p. unfold current_at. destruct (lookup (root p) (memory s)) as [c|].
  - split;[intro;now exists c|]. intros [x [Eq Now]]. now injection Eq as <-.
  - split;[discriminate|intros [x [Bad _]];discriminate].
Qed.

Theorem fetch_requires_current : forall s p w, fetch (memory s) p = Some w -> current_at s p = true.
Proof.
  intros * Run. unfold fetch in Run. unfold current_at.
  destruct (lookup (root p) (memory s)) as [c|];[|discriminate].
  destruct (current p c);[reflexivity|discriminate].
Qed.

Theorem current_never_expired : forall s p, current_at s p = true -> ~ expired s p.
Proof.
  intros * Now. apply current_at_exact in Now as (c & At & Ver).
  intros [_ Old]. rewrite At in Old. destruct Old as (g & Stamp & Lt).
  unfold current in Ver. rewrite Stamp,Nat.eqb_eq in Ver. lia.
Qed.

Theorem endpoint_loss : forall s ops t p, live s -> replay_caller s ops = Some t ->
  current_at s p = true -> current_at t p = negb (loses_borrow p ops).
Proof.
  intros * Live Run Now. apply current_at_exact in Now as (c & At & Ver).
  apply Bool.eq_true_iff_eq. rewrite current_at_exact,negb_true_iff.
  symmetry. exact (current_after_replay _ _ _ _ _ Live Run At Ver).
Qed.

Theorem endpoint_expiry : forall s t p, store_boundary s t = true ->
  current_at s p = true -> (expired t p <-> current_at t p = false).
Proof.
  intros * Valid Now. apply store_boundary_exact in Valid as [Live Hist].
  apply replay_caller_exact in Hist as [ops Run].
  rewrite (endpoint_loss _ _ _ _ Live Run Now),negb_false_iff.
  apply current_at_exact in Now as (c & At & Ver). exact (expiry_exact _ _ _ _ _ Live Run At Ver).
Qed.

Theorem endpoint_loss_agreement : forall s left right t p,
  live s -> replay_caller s left = Some t -> replay_caller s right = Some t ->
  current_at s p = true -> loses_borrow p left = loses_borrow p right.
Proof.
  intros * Live A B Now. pose proof (endpoint_loss _ _ _ _ Live A Now) as L.
  pose proof (endpoint_loss _ _ _ _ Live B Now) as R.
  destruct (loses_borrow p left),(loses_borrow p right);cbn [negb] in *;congruence.
Qed.

Theorem endpoint_keep_prefix : forall s ops t p, live s -> replay_caller s ops = Some t ->
  current_at s p = true -> current_at t p = true ->
  forall k u, replay_caller s (firstn k ops) = Some u -> current_at u p = true.
Proof.
  intros * Live Run Start End k u Before.
  rewrite (endpoint_loss _ _ _ _ Live Run Start),negb_true_iff in End.
  apply current_at_exact in Start as (c & At & Ver).
  apply current_at_exact. exact (borrow_retained _ _ _ _ _ Live Run At Ver
    (proj2 (first_loss_none _ _) End) k u Before).
Qed.

Theorem endpoint_expiry_cut : forall s ops t p,
  live s -> replay_caller s ops = Some t -> current_at s p = true -> current_at t p = false ->
  exists! i, i < length ops /\
    forall k u, replay_caller s (firstn k ops) = Some u ->
      (current_at u p = true <-> k <= i).
Proof.
  intros * Live Run Start End.
  rewrite (endpoint_loss _ _ _ _ Live Run Start),negb_false_iff in End.
  apply current_at_exact in Start as (c & At & Ver).
  destruct (first_loss p ops) as [i|] eqn:Found.
  - pose proof (proj1 (first_loss_at _ _ _ Found)) as Bound.
    assert (Window : forall k u, replay_caller s (firstn k ops) = Some u ->
      (current_at u p = true <-> k <= i)).
    { intros k u Before. destruct (borrow_window _ _ _ _ _ _ Live Run At Ver Found k)
        as (v & Same & _ & Valid). rewrite Before in Same. injection Same as <-.
      now rewrite current_at_exact. }
    exists i. split;[now split|]. intros j [_ Other].
    destruct (replay_prefix_state _ _ _ Run i) as [u [Before _]].
    destruct (replay_prefix_state _ _ _ Run j) as [v [After _]].
    apply Nat.le_antisymm.
    + exact (proj1 (Other _ _ Before) (proj2 (Window _ _ Before) (le_n i))).
    + exact (proj1 (Window _ _ After) (proj2 (Other _ _ After) (le_n j))).
  - apply first_loss_none in Found. congruence.
Qed.

Theorem endpoint_revision_agreement : forall s t a c d left right, live s ->
  lookup a (memory s) = Some c -> lookup a (memory t) = Some d ->
  replay_caller s left = Some t -> replay_caller s right = Some t ->
  revisions a left = revisions a right.
Proof.
  intros * Live At End A B. pose proof (root_generation_exact _ _ _ _ _ _ Live A At End).
  pose proof (root_generation_exact _ _ _ _ _ _ Live B At End). lia.
Qed.
