(* In one caller step the remaining cost to a reachable target can
   fall by at most one. Count instructions, independently of wall time. *)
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
Import ListNotations.
Local Open Scope nat_scope.

Theorem cost_enter : forall s t v, live s ->
  history_cost s t <= S (history_cost (State ((next s,Cell 0 v)::memory s) (S (next s))) t).
Proof.
  intros s t v Live.
  assert (Write : restore_cost (memory s) (memory t) <=
      restore_cost ((next s,Cell 0 v)::memory s) (memory t)).
  { apply restore_cost_monotone. intros a d _. cbn [lookup].
    destruct (a =? next s) eqn:Test; [|lia]. apply Nat.eqb_eq in Test. subst a.
    rewrite (lookup_beyond_clock _ _ Live (le_n _)). apply birth_cost. }
  unfold history_cost,retire_cost. cbn [next memory map fst filter].
  destruct (root_missing (memory t) (next s));cbn [length];lia.
Qed.

Theorem cost_request : forall s t, history_cost s t <=
  S (history_cost (State (memory s) (S (next s))) t).
Proof. intros. unfold history_cost. cbn [memory next]. lia. Qed.

Theorem cost_write : forall s t b p v u, live t ->
  caller_step s (ChangeObject b p v) = Some u ->
  history_cost s t <= S (history_cost u t).
Proof.
  intros * End Run. assert (Unchanged : forall a, a <> root p ->
    lookup a (memory s) = lookup a (memory u)).
  { intros a Ne. symmetry. exact (change_elsewhere _ _ _ _ _ _ Run Ne). }
  apply change_parts in Run as (c & changed & At & Now & SetAt & ->).
  unfold history_cost,retire_cost. cbn [memory next]. rewrite update_roots.
  assert (Bound : restore_cost (memory s) (memory t) <=
    S (restore_cost (update (root p) (modified_cell c b changed) (memory s)) (memory t))).
  { apply (restore_cost_one (memory t) (memory s)
      (update (root p) (modified_cell c b changed) (memory s)) (root p) (live_addresses _ _ End) Unchanged).
    intros d. rewrite At,(update_same _ _ _ _ At). apply root_cost_change. }
  unfold modified_cell in Bound. lia.
Qed.

Theorem released_missing : forall s a u t, live s -> live t ->
  release a s = Some u -> history u t -> root_missing (memory t) a = true.
Proof.
  intros * Live End Step Rest. apply root_missing_exact.
  intro Found. apply in_map_iff in Found as [[key c] [Eq Hit]].
  cbn [fst] in Eq. subst key.
  pose proof (stack_member_lookup _ _ _ _ End Hit) as At.
  rewrite (no_reused_root _ _ _ _ Live Step Rest) in At. discriminate.
Qed.

Theorem cost_leave : forall s a u t, live s -> live t ->
  release a s = Some u -> history u t -> history_cost s t = S (history_cost u t).
Proof.
  intros * Live End Step Rest.
  pose proof (released_missing _ _ _ _ Live End Step Rest) as Missing.
  assert (Same : restore_cost (memory s) (memory t) = restore_cost (memory u) (memory t)).
  { apply restore_cost_equal. intros k Hit. symmetry. apply (release_elsewhere _ _ _ _ Step).
    intro Eq. subst k. exact (proj1 (root_missing_exact _ _) Missing Hit). }
  unfold history_cost. rewrite Same. clear Same.
  destruct s as [[|[key c] tail] n]; [discriminate|].
  unfold release in Step. cbn [memory next] in Step.
  destruct (a =? key) eqn:Test;[|discriminate]. apply Nat.eqb_eq in Test. subst key.
  injection Step as <-. unfold retire_cost. cbn [memory next map fst filter].
  rewrite Missing. cbn [length]. lia.
Qed.

Theorem cost_per_edit : forall s op u t, live s -> live t ->
  caller_step s op = Some u -> history u t -> history_cost s t <= S (history_cost u t).
Proof.
  intros s [v|a|b p v|E ds reply] u t Live End Step Rest.
  - injection Step as <-. now apply cost_enter.
  - rewrite (cost_leave _ _ _ _ Live End Step Rest). reflexivity.
  - exact (cost_write _ _ _ _ _ _ End Step).
  - apply request_exact in Step as [_ ->]. apply cost_request.
Qed.

Theorem history_cost_zero : forall t, live t -> history_cost t t = 0.
Proof.
  intros * Live. unfold history_cost. rewrite Nat.sub_diag,(retire_cost_none _ _ (incl_refl _)),
    (restore_cost_zero _ Live). reflexivity.
Qed.

Theorem history_cost_lower : forall s ops t, live s -> replay_caller s ops = Some t ->
  history_cost s t <= length ops.
Proof.
  intros s ops. revert s. induction ops as [|op rest IH];intros s t Live Run.
  - injection Run as <-. now rewrite (history_cost_zero _ Live).
  - cbn [replay_caller] in Run. destruct (caller_step s op) as [u|] eqn:Step;[|discriminate].
    pose proof (replay_caller_follow _ _ _ Run _ (Idle u)) as Past.
    pose proof (caller_step_live _ _ _ Live Step) as Mid.
    pose proof (proj1 (proj2 (history_progress _ _ Past Mid))) as End.
    specialize (IH u t Mid Run). pose proof (cost_per_edit _ _ _ _ Live End Step Past).
    cbn [length]. lia.
Qed.
