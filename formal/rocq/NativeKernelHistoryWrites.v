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
From CppL Require Import NativeKernelHistoryMinimum.
From CppL Require Import NativeKernelHistoryDuration.
From CppL Require Import NativeKernelHistoryLengths.
From CppL Require Import NativeKernelCallerSpans.
From CppL Require Import NativeKernelHistoryWork.
Import ListNotations.
Local Open Scope nat_scope.


(* Writes and releases are independent lower bounds. Extra scope
   operations cannot pay off a cell restoration. *)
Theorem restore_per_edit : forall s op u t, live s -> live t ->
  caller_step s op = Some u -> history u t ->
  restore_cost (memory s) (memory t) <=
    (if is_change op then 1 else 0) + restore_cost (memory u) (memory t).
Proof.
  intros s [v|a|b p v|E ds reply] u t Live End Step Past.
  - injection Step as <-. cbn [is_change Nat.add memory].
    apply restore_cost_monotone. intros a d _. cbn [lookup].
    destruct (a =? next s) eqn:Test; [|lia]. apply Nat.eqb_eq in Test. subst a.
    rewrite (lookup_beyond_clock _ _ Live (le_n _)). apply birth_cost.
  - pose proof (released_missing _ _ _ _ Live End Step Past) as Missing.
    cbn [is_change Nat.add]. apply Nat.eq_le_incl.
    apply restore_cost_equal. intros k Hit. symmetry. apply (release_elsewhere _ _ _ _ Step).
    intro Eq. subst k. exact (proj1 (root_missing_exact _ _) Missing Hit).
  - pose proof (cost_write _ _ _ _ _ _ End Step) as Bound.
    apply change_parts in Step as (c & changed & At & Now & SetAt & ->).
    unfold history_cost,retire_cost in Bound. cbn [is_change Nat.add memory next] in *.
    rewrite update_roots in Bound. lia.
  - apply request_exact in Step as [_ ->]. reflexivity.
Qed.

Theorem write_lower : forall s ops t, live s -> replay_caller s ops = Some t ->
  restore_cost (memory s) (memory t) <= length (filter is_change ops).
Proof.
  intros s ops. revert s. induction ops as [|op rest IH];intros s t Live Run.
  - injection Run as <-. now rewrite (restore_cost_zero _ Live).
  - cbn [replay_caller] in Run. destruct (caller_step s op) as [u|] eqn:Step;[|discriminate].
    pose proof (caller_step_live _ _ _ Live Step) as Mid.
    pose proof (replay_caller_follow _ _ _ Run _ (Idle u)) as Past.
    pose proof (proj1 (proj2 (history_progress _ _ Past Mid))) as End.
    specialize (IH u t Mid Run). pose proof (restore_per_edit _ _ _ _ Live End Step Past).
    cbn [filter]. destruct (is_change op);cbn [length];lia.
Qed.

Theorem work_excess : forall s ops t, live s -> replay_caller s ops = Some t ->
  length ops - history_cost s t =
  transient_count (next s) (memory t) ops +
    (length (filter is_change ops) - restore_cost (memory s) (memory t)).
Proof.
  intros * Live Run. pose proof (write_lower _ _ _ Live Run).
  rewrite (work_breakdown _ _ _ Live Run). unfold history_cost. lia.
Qed.

Theorem shortest_characterization : forall s ops t, live s -> replay_caller s ops = Some t ->
  (history_cost s t = length ops <->
    transient_count (next s) (memory t) ops = 0 /\
    restore_cost (memory s) (memory t) = length (filter is_change ops)).
Proof.
  intros * Live Run. pose proof (write_lower _ _ _ Live Run).
  rewrite (work_breakdown _ _ _ Live Run). unfold history_cost. lia.
Qed.

Theorem shortest_work_agreement : forall s t xs ys, live s ->
  replay_caller s xs = Some t -> replay_caller s ys = Some t ->
  length xs = history_cost s t -> length ys = history_cost s t ->
  length (filter opens_scope xs) = length (filter opens_scope ys) /\
  length (filter closes_scope xs) = length (filter closes_scope ys) /\
  length (filter is_change xs) = length (filter is_change ys) /\
  length (filter spends_tick xs) = length (filter spends_tick ys).
Proof.
  intros * Live X Y A B. pose proof (caller_totals _ _ _ X).
  pose proof (caller_totals _ _ _ Y).
  pose proof (release_account _ _ _ Live X). pose proof (release_account _ _ _ Live Y).
  symmetry in A. symmetry in B. apply (shortest_characterization _ _ _ Live X) in A.
  apply (shortest_characterization _ _ _ Live Y) in B. lia.
Qed.
