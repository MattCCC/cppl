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
Import ListNotations.
Local Open Scope nat_scope.


Definition time_possible s t k :=
  within_budget s t k &&
    match memory s,memory t with
    | [],[] => (next s <? next t) || (k =? 0)
    | _,_ => true
    end.

Theorem possible_duration : forall s t k, live s -> has_duration s t k ->
  time_possible s t k = true.
Proof.
  intros s t k Live [ops [Run <-]]. unfold time_possible. apply andb_true_iff. split.
  - apply (budget_exact _ _ _ Live). exists ops. auto.
  - pose proof (replay_caller_follow _ _ _ Run _ (Idle s)) as Past.
    pose proof (proj1 (history_progress _ _ Past Live)) as Le.
    destruct s as [[|e tail] n],t as [[|d rest] m];try reflexivity.
    cbn [memory next] in *. apply orb_true_iff. rewrite Nat.ltb_lt,Nat.eqb_eq.
    destruct (Nat.eq_dec n m) as [->|Ne];[|lia]. rewrite (frozen_empty _ _ Run). now right.
Qed.

Theorem shortest_duration : forall s t, live s -> history s t ->
  has_duration s t (history_cost s t).
Proof.
  intros * Live Past. pose proof (history_boundary _ _ Live Past) as Valid.
  exists (boundary_script plain_platform s t).
  exact (conj (boundary_script_exact _ _ _ Live Valid) (boundary_script_cost _ _ _ Live Valid)).
Qed.

Theorem duration_from_cell : forall s t k, live s -> memory s <> [] ->
  within_budget s t k = true -> has_duration s t k.
Proof.
  intros * Live Non Budget. apply (budget_exact _ _ _ Live) in Budget as [ops [Run Bound]].
  replace k with (k-length ops+length ops) by lia.
  apply (duration_compose _ s);[now apply duration_nonempty|]. now exists ops.
Qed.

Theorem duration_to_cell : forall s t k, live s -> memory t <> [] ->
  within_budget s t k = true -> has_duration s t k.
Proof.
  intros * Live Non Budget. apply (budget_exact _ _ _ Live) in Budget as [ops [Run Bound]].
  replace k with (length ops+(k-length ops)) by lia.
  apply (duration_compose _ t);[now exists ops|]. now apply duration_nonempty.
Qed.

Theorem duration_decision : forall s t k, live s ->
  (time_possible s t k = true <-> has_duration s t k).
Proof.
  intros s t k Live. split;[|now apply possible_duration].
  unfold time_possible. rewrite andb_true_iff. intros [Budget Test].
  destruct s as [[|e tail] n],t as [[|d rest] m].
  - cbn [memory next] in Test. rewrite orb_true_iff,Nat.ltb_lt,Nat.eqb_eq in Test.
    destruct Test as [Lt| ->].
    + unfold within_budget in Budget. rewrite andb_true_iff,Nat.leb_le in Budget.
      destruct Budget as [_ Bound]. apply duration_empty_growing;[assumption|].
      unfold history_cost in Bound. cbn [next] in Bound. lia.
    + apply (budget_zero _ _ Live) in Budget. rewrite Budget. exists []. now split.
  - apply duration_to_cell;[assumption|discriminate|assumption].
  - apply duration_from_cell;[assumption|discriminate|assumption].
  - apply duration_from_cell;[assumption|discriminate|assumption].
Qed.

Theorem duration_zero : forall s t, has_duration s t 0 <-> s = t.
Proof.
  intros s t. split.
  - intros [[|x rest] [Run Len]];[now injection Run|discriminate].
  - intros ->. exists []. now split.
Qed.
