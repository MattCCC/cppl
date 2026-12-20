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
Import ListNotations.
Local Open Scope nat_scope.


(* Durations can be checked without trusting a supplied caller script. *)
Fixpoint time_table (ps : list caller_span) ks :=
  match ps,ks with
  | [],[] => true
  | p::rest,k::tail => time_possible (fst p) (snd p) k && time_table rest tail
  | _,_ => false
  end.

Theorem table_sound : forall ps ks, spans_live ps -> time_table ps ks = true ->
  exists gaps, spans_realized ps gaps /\ map (@length _) gaps = ks.
Proof.
  intros ps ks Live. revert ks. induction Live as [|p ps Head Tail IH];intros [|k ks] Hit.
  - exists []. split;[constructor|reflexivity].
  - discriminate.
  - discriminate.
  - cbn [time_table] in Hit. rewrite andb_true_iff,(duration_decision _ _ _ Head) in Hit.
    destruct Hit as [[ops [Run Len]] More]. destruct (IH _ More) as [gs [Runs Lens]].
    exists (ops::gs). split;[now constructor|]. cbn [map]. now rewrite Len,Lens.
Qed.

Theorem table_complete : forall ps gaps, spans_live ps -> spans_realized ps gaps ->
  time_table ps (map (@length _) gaps) = true.
Proof.
  intros * Lives Runs. induction Runs as [|p ops ps gs Hit Runs IH];[reflexivity|].
  inversion Lives as [|? ? Live Tail];subst.
  cbn [map time_table]. rewrite (IH Tail),andb_true_r,(duration_decision _ _ _ Live).
  now exists ops.
Qed.

Theorem time_table_exact : forall ps ks, spans_live ps ->
  (time_table ps ks = true <-> exists gaps, spans_realized ps gaps /\ map (@length _) gaps = ks).
Proof.
  intros * Lives. split;[now apply table_sound|].
  intros [gaps [Runs <-]]. exact (table_complete _ _ Lives Runs).
Qed.

Theorem time_table_feasible : forall ps ks, spans_live ps -> time_table ps ks = true ->
  spans_valid ps = true /\ gap_cost ps <= list_sum ks.
Proof.
  intros * Lives Check. destruct (table_sound _ _ Lives Check) as [gaps [Runs <-]].
  apply gap_budget_exact. split;[assumption|]. exists gaps. now split.
Qed.

Theorem time_table_minimum : forall ps, spans_live ps ->
  (time_table ps (map span_cost ps) = true <-> spans_valid ps = true).
Proof.
  intros * Lives. split.
  - intro Check. exact (proj1 (time_table_feasible _ _ Lives Check)).
  - intro Valid. rewrite <- (reconstructed_lengths plain_platform _ Valid).
    exact (table_complete _ _ Lives (spans_reconstruct _ _ Valid)).
Qed.

Theorem optimal_table_unique : forall ps ks, spans_live ps -> time_table ps ks = true ->
  gap_cost ps = list_sum ks -> ks = map span_cost ps.
Proof.
  intros * Lives Hit. destruct (table_sound _ _ Lives Hit) as [gs [Runs <-]].
  exact (proj1 (gap_optimal_iff _ _ Lives Runs)).
Qed.
