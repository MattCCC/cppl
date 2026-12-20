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
From CppL Require Import NativeKernelAssignProjection.
From CppL Require Import NativeKernelCellDistance.
From CppL Require Import NativeKernelCallerExchange NativeKernelRetireDistance.
From CppL Require Import NativeKernelHistoryCost.
From CppL Require Import NativeKernelHistoryLower.
Import ListNotations.
Local Open Scope nat_scope.


(* An executable budget test on a pair of caller snapshots. *)
Definition within_budget s t fuel := check_boundary s t && (history_cost s t <=? fuel).

Theorem script_minimal : forall E s ops t, live s -> replay_caller s ops = Some t ->
  length (boundary_script E s t) <= length ops.
Proof.
  intros * Live Run.
  pose proof (replay_caller_follow _ _ _ Run _ (Idle s)) as Past.
  rewrite (boundary_script_cost _ _ _ Live (history_boundary _ _ Live Past)).
  exact (history_cost_lower _ _ _ Live Run).
Qed.

Theorem budget_exact : forall s t fuel, live s ->
  (within_budget s t fuel = true <->
    exists ops, replay_caller s ops = Some t /\ length ops <= fuel).
Proof.
  intros * Live. unfold within_budget. rewrite andb_true_iff,Nat.leb_le. split.
  - intros [Ok Size]. exists (boundary_script plain_platform s t).
    rewrite (boundary_script_cost _ _ _ Live Ok). split; [now apply boundary_script_exact|assumption].
  - intros [ops [Run Bound]]. split.
    + apply history_boundary; [assumption|]. now apply replay_caller_exact;exists ops.
    + exact (Nat.le_trans _ _ _ (history_cost_lower _ _ _ Live Run) Bound).
Qed.

Theorem budget_zero : forall s t, live s -> (within_budget s t 0 = true <-> s = t).
Proof.
  intros * Live. rewrite (budget_exact _ _ _ Live). split.
  - intros [[|o rest] [Run Bound]]; [now injection Run|inversion Bound].
  - intros ->. exists []. now split.
Qed.

Theorem history_cost_identity : forall s t, live s -> history s t ->
  (history_cost s t = 0 <-> s = t).
Proof.
  intros * Live Past. rewrite <- (budget_zero _ _ Live).
  unfold within_budget. rewrite (history_boundary _ _ Live Past),andb_true_l,Nat.leb_le. lia.
Qed.

Theorem cost_triangle : forall s u t, live s -> history s u -> history u t ->
  history_cost s t <= history_cost s u + history_cost u t.
Proof.
  intros * Live A B. pose proof (proj1 (proj2 (history_progress _ _ A Live))) as Mid.
  pose proof (history_boundary _ _ Live A) as Left.
  pose proof (history_boundary _ _ Mid B) as Right.
  rewrite <- (boundary_script_cost plain_platform _ _ Live Left),
    <- (boundary_script_cost plain_platform _ _ Mid Right),<- length_app.
  apply history_cost_lower; [assumption|]. apply replay_caller_split.
  exists u. split; now apply boundary_script_exact.
Qed.

Theorem optimal_cut : forall s u t xs ys, live s ->
  replay_caller s xs = Some u -> replay_caller u ys = Some t ->
  history_cost s t = length (xs ++ ys) ->
  history_cost s u = length xs /\ history_cost u t = length ys /\
  history_cost s t = history_cost s u + history_cost u t.
Proof.
  intros * Live X Y Opt. rewrite length_app in Opt.
  pose proof (replay_caller_follow _ _ _ X _ (Idle s)) as A.
  pose proof (replay_caller_follow _ _ _ Y _ (Idle u)) as B.
  pose proof (proj1 (proj2 (history_progress _ _ A Live))) as Mid.
  pose proof (cost_triangle _ _ _ Live A B).
  pose proof (history_cost_lower _ _ _ Live X).
  pose proof (history_cost_lower _ _ _ Mid Y). lia.
Qed.

Theorem optimal_no_loop : forall s u t xs loop ys, live s ->
  replay_caller s xs = Some u -> replay_caller u loop = Some u ->
  replay_caller u ys = Some t -> history_cost s t = length (xs ++ loop ++ ys) ->
  loop = [].
Proof.
  intros * Live X Loop Y Opt.
  assert (Short : replay_caller s (xs ++ ys) = Some t).
  { apply replay_caller_split. now exists u. }
  pose proof (history_cost_lower _ _ _ Live Short).
  rewrite !length_app in *. destruct loop;[reflexivity|]. cbn [length] in Opt. lia.
Qed.
