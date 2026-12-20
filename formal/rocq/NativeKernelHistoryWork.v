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


(* A new object that vanishes before the next snapshot requires an
   additional pop. Count those objects by their birth clocks. *)
Fixpoint transient_count n target ops :=
  match ops with
  | [] => 0
  | op::rest =>
    let k := if spends_tick op then S n else n in
    (if opens_scope op && root_missing target n then 1 else 0) +
      transient_count k target rest
  end.

Definition is_change op :=
  match op with ChangeObject _ _ _ => true | _ => false end.

Theorem partition_edits : forall ops,
  length ops = length (filter spends_tick ops) +
    length (filter closes_scope ops) + length (filter is_change ops).
Proof.
  induction ops as [|[v|a|b p v|E ds reply] rest IH];cbn [length filter spends_tick closes_scope is_change];lia.
Qed.

Theorem next_step_exact : forall s op u, caller_step s op = Some u ->
  next u = if spends_tick op then S (next s) else next s.
Proof.
  intros * Step. pose proof (proj1 (caller_totals _ _ _ (proj2 (replay_caller_one _ _ _) Step))) as Size.
  cbn [filter] in Size. destruct (spends_tick op);cbn [length] in Size;lia.
Qed.

Theorem retirement_step : forall s op u t, live s -> live t ->
  caller_step s op = Some u -> history u t ->
  retire_cost (memory u) (memory t) + (if closes_scope op then 1 else 0) =
  retire_cost (memory s) (memory t) +
    (if opens_scope op && root_missing (memory t) (next s) then 1 else 0).
Proof.
  intros s [v|a|b p v|E ds reply] u t Live End Step Past.
  - injection Step as <-. unfold retire_cost.
    cbn [opens_scope closes_scope andb memory map fst filter].
    destruct (root_missing (memory t) (next s));cbn [length];lia.
  - pose proof (released_missing _ _ _ _ Live End Step Past) as Missing.
    destruct s as [[|[key c] tail] n]; [discriminate|].
    cbn [caller_step release memory next] in Step.
    destruct (a =? key) eqn:Test;[|discriminate]. apply Nat.eqb_eq in Test. subst key.
    injection Step as <-. unfold retire_cost.
    cbn [opens_scope closes_scope andb memory map fst filter].
    rewrite Missing. cbn [length]. lia.
  - apply change_parts in Step as (c & changed & At & Now & SetAt & ->).
    unfold retire_cost. cbn [memory closes_scope opens_scope andb]. now rewrite update_roots.
  - apply request_exact in Step as [_ ->]. reflexivity.
Qed.

Theorem release_account : forall s ops t, live s -> replay_caller s ops = Some t ->
  length (filter closes_scope ops) = retire_cost (memory s) (memory t) +
    transient_count (next s) (memory t) ops.
Proof.
  intros s ops. revert s. induction ops as [|op rest IH];intros s t Live Run.
  - injection Run as <-. rewrite (retire_cost_none _ _ (incl_refl _)). reflexivity.
  - cbn [replay_caller] in Run. destruct (caller_step s op) as [u|] eqn:Step;[|discriminate].
    pose proof (caller_step_live _ _ _ Live Step) as Mid.
    pose proof (replay_caller_follow _ _ _ Run _ (Idle u)) as Past.
    pose proof (proj1 (proj2 (history_progress _ _ Past Mid))) as End.
    specialize (IH u t Mid Run). rewrite (next_step_exact _ _ _ Step) in IH.
    pose proof (retirement_step _ _ _ _ Live End Step Past).
    cbn [filter transient_count]. destruct (closes_scope op);cbn [length];lia.
Qed.

Theorem work_breakdown : forall s ops t, live s -> replay_caller s ops = Some t ->
  length ops = next t - next s + retire_cost (memory s) (memory t) +
    transient_count (next s) (memory t) ops + length (filter is_change ops).
Proof.
  intros * Live Run. pose proof (proj1 (caller_totals _ _ _ Run)).
  rewrite (partition_edits ops),(release_account _ _ _ Live Run). lia.
Qed.
