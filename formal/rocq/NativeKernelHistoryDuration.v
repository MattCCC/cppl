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
Import ListNotations.
Local Open Scope nat_scope.


(* Exact lengths distinguish a frozen empty stack from all other reachable pairs. *)
Definition has_duration s t k :=
  exists ops, replay_caller s ops = Some t /\ length ops = k.

Theorem duration_compose : forall s u t i j, has_duration s u i -> has_duration u t j ->
  has_duration s t (i+j).
Proof.
  intros * [xs [Run <-]] [ys [Rest <-]]. exists (xs ++ ys).
  rewrite length_app. split; [apply replay_caller_split; now exists u|reflexivity].
Qed.

Theorem duration_repeat : forall s op, caller_step s op = Some s ->
  forall k, has_duration s s k.
Proof.
  intros * Step k. exists (List.repeat op k). rewrite repeat_length. split;[|reflexivity].
  induction k; [reflexivity|]. cbn [List.repeat replay_caller]. now rewrite Step.
Qed.

Theorem duration_nonempty : forall s, memory s <> [] -> forall k, has_duration s s k.
Proof.
  intros [[|[a [g v]] tail] n] Non;[contradiction|].
  apply (duration_repeat _ (set_root a false v)).
  exact (set_root_step [] a (Cell g v) tail n false v (fun H => H)).
Qed.

Theorem duration_ticks : forall M n m, n <= m -> has_duration (State M n) (State M m) (m-n).
Proof.
  intros * Step. exists (wait_ticks plain_platform n m).
  split;[now apply wait_ticks_exact|]. unfold wait_ticks. apply repeat_length.
Qed.

Theorem duration_empty_tick : forall n k,
  has_duration (State [] n) (State [] (S n)) (S (S k)).
Proof.
  intros n k. replace (S (S k)) with (1+(k+1)) by lia.
  apply (duration_compose _ (State [(n,Cell 0 VUnit)] (S n))).
  - exists [EnterScope VUnit]. now split.
  - apply (duration_compose _ (State [(n,Cell 0 VUnit)] (S n))).
    + apply duration_nonempty. discriminate.
    + exists [LeaveScope n]. split;[|reflexivity]. apply replay_caller_one.
      cbn [caller_step release memory next]. rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem duration_empty_growing : forall n m k, n < m -> m-n <= k ->
  has_duration (State [] n) (State [] m) k.
Proof.
  intros n m k Less Bound. destruct (Nat.eq_dec (m-n) k) as [<-|Diff].
  - apply duration_ticks. lia.
  - replace k with (S (S (k - (m-n) - 1)) + (m - S n)) by lia.
    apply (duration_compose _ (State [] (S n)));[apply duration_empty_tick|].
    apply duration_ticks. lia.
Qed.

Theorem empty_needs_tick : forall n op u, caller_step (State [] n) op = Some u ->
  next u = S n.
Proof.
  intros n [v|a|b p v|E ds reply] u Step.
  - now injection Step as <-.
  - discriminate.
  - apply change_parts in Step as (c & changed & At & _). discriminate.
  - apply request_exact in Step as [_ ->]. reflexivity.
Qed.

Theorem frozen_empty : forall n ops, replay_caller (State [] n) ops = Some (State [] n) ->
  ops = [].
Proof.
  intros n [|op rest] Run; [reflexivity|]. cbn [replay_caller] in Run.
  destruct (caller_step (State [] n) op) as [u|] eqn:Step;[|discriminate].
  pose proof (caller_step_live (State [] n) _ _ I Step) as Live.
  pose proof (replay_caller_follow _ _ _ Run _ (Idle u)) as Past.
  pose proof (proj1 (history_progress _ _ Past Live)) as Le.
  rewrite (empty_needs_tick _ _ _ Step) in Le. cbn [next] in Le. lia.
Qed.
