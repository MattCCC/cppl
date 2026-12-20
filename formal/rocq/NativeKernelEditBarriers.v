(* The schedule changes only writes. Stack operations and service
   requests retain their positions, arguments and operation clocks. *)
From Stdlib Require Import List Bool Arith Lia ZArith Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelCallerExpiry.
From CppL Require Import NativeKernelBorrowWindow NativeKernelSlotReplacement NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelPathOrder NativeKernelProjectionApart.
From CppL Require Import NativeKernelAssignProjection.
From CppL Require Import NativeKernelBorrowFrame NativeKernelProjectionExchange NativeKernelSelectorExchange NativeKernelWritableProjection NativeKernelPathExchange.
From CppL Require Import NativeKernelCallerExchange.
From CppL Require Import NativeKernelCallerPermutation.
From CppL Require Import NativeKernelCallerSwaps.
From CppL Require Import NativeKernelSwapCoverage.
From CppL Require Import NativeKernelEditSelection.
From CppL Require Import NativeKernelEditFront.
From CppL Require Import NativeKernelEditPlan.
Import ListNotations.
Local Open Scope nat_scope.

Definition fixed_edit op :=
  match op with ChangeObject _ _ _ => None | _ => Some op end.

Theorem independent_writes : forall a b, independent_edits a b = true ->
  fixed_edit a = None /\ fixed_edit b = None.
Proof. intros [] [];try discriminate;now split. Qed.

Theorem swap_fixed : forall i ops result, swap_edit i ops = Some result ->
  map fixed_edit ops = map fixed_edit result.
Proof.
  intros * Step. apply swap_edit_exact in Step as (front & a & b & tail & _ & -> & -> & Apart).
  destruct (independent_writes _ _ Apart) as [A B]. rewrite !map_app.
  cbn [map]. now rewrite A,B.
Qed.

Theorem swaps_fixed : forall script ops result, edit_swaps script ops = Some result ->
  map fixed_edit ops = map fixed_edit result.
Proof.
  induction script as [|i rest IH];intros ops result Run.
  - now injection Run as <-.
  - cbn [edit_swaps] in Run. destruct (swap_edit i ops) as [mid|] eqn:Step; [|discriminate].
    rewrite (swap_fixed _ _ _ Step). now apply IH.
Qed.

Theorem fixed_edit_index : forall plan ops result, order_edits plan ops = Some result ->
  forall i op, fixed_edit op = Some op -> (nth_error ops i = Some op <-> nth_error result i = Some op).
Proof.
  intros * Run i op Fixed.
  pose proof (f_equal (fun xs => nth_error xs i) (swaps_fixed _ _ _ (plan_compiled _ _ _ Run))) as Eq.
  cbn beta in Eq. rewrite !nth_error_map in Eq.
  assert (Unique : forall x, fixed_edit x = Some op -> x = op).
  { intros [| | |];cbn [fixed_edit];congruence. }
  destruct (nth_error ops i) as [x|], (nth_error result i) as [y|]; cbn [option_map] in Eq;
    split;intros Hit;try discriminate;injection Hit as ->;
    try (rewrite Fixed in Eq;discriminate);
    f_equal;apply Unique;congruence.
Qed.

Lemma fixed_clock_effect : forall op,
  spends_tick op = match fixed_edit op with None => false | Some x => spends_tick x end.
Proof. intros [];reflexivity. Qed.

Definition clock_before n ops i := n + length (filter spends_tick (firstn i ops)).

Lemma same_clock_cost : forall xs ys, map fixed_edit xs = map fixed_edit ys ->
  length (filter spends_tick xs) = length (filter spends_tick ys).
Proof.
  induction xs as [|x xs IH];intros [|y ys] Eq; try discriminate;[reflexivity|].
  injection Eq as E F. cbn [filter]. rewrite (fixed_clock_effect x),E,<- (fixed_clock_effect y).
  destruct (spends_tick y);cbn [length];now rewrite (IH _ F).
Qed.

Theorem edit_clock_fixed : forall plan ops result, order_edits plan ops = Some result ->
  forall n i, clock_before n ops i = clock_before n result i.
Proof.
  intros * Run n i. unfold clock_before. f_equal. apply same_clock_cost.
  now rewrite <- !firstn_map,(swaps_fixed _ _ _ (plan_compiled _ _ _ Run)).
Qed.

Theorem edit_prefix_clock : forall plan ops result, order_edits plan ops = Some result ->
  forall s i t u, replay_caller s (firstn i ops) = Some t ->
    replay_caller s (firstn i result) = Some u -> next t = next u.
Proof.
  intros * Run s i t u Left Right.
  rewrite (proj1 (caller_totals _ _ _ Left)),(proj1 (caller_totals _ _ _ Right)).
  exact (edit_clock_fixed _ _ _ Run _ _).
Qed.

Theorem request_clock_fixed : forall plan ops result, order_edits plan ops = Some result ->
  forall s i E ds reply t u, nth_error ops i = Some (RequestSpace E ds reply) ->
  replay_caller s (firstn i ops) = Some t -> replay_caller s (firstn i result) = Some u ->
  nth_error result i = Some (RequestSpace E ds reply) /\
  serve E (next t) 0 ds = serve E (next u) 0 ds.
Proof.
  intros * Run s i E ds reply t u At A B. split.
  - exact (proj1 (fixed_edit_index _ _ _ Run i (RequestSpace E ds reply) eq_refl) At).
  - now rewrite (edit_prefix_clock _ _ _ Run _ _ _ _ A B).
Qed.
