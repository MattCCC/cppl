(* The witness has exactly one clock-advancing operation per tick,
   one pop per missing cell, and the required writes at each target. *)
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
Import ListNotations.
Local Open Scope nat_scope.

Definition history_cost s t :=
  next t - next s + retire_cost (memory s) (memory t) + restore_cost (memory s) (memory t).

Fixpoint generation_sum (M : heap) :=
  match M with [] => 0 | (_,c)::rest => generation c + generation_sum rest end.

Lemma lookup_beyond_clock : forall s a, live s -> next s <= a -> lookup a (memory s) = None.
Proof.
  intros * Live Late. destruct (lookup a (memory s)) as [c|] eqn:Found; [|reflexivity].
  pose proof (stacked_below _ _ Live _ _ Found). lia.
Qed.

Theorem fresh_restore_cost : forall s M, live s ->
  Forall (fun e => next s <= fst e) M ->
  restore_cost (memory s) M = generation_sum M.
Proof.
  intros s M Live High. induction High as [|[a c] rest Above More IH];[reflexivity|].
  cbn [restore_cost generation_sum]. now rewrite (lookup_beyond_clock s a Live Above),IH.
Qed.

Theorem link_restore_cost : forall old final, linked_cells old final ->
  forall front, NoDup (map fst (front ++ old)) ->
  restore_cost (front ++ old) final = length (restore_cells old final).
Proof.
  intros old final Links. induction Links as [|[a c] [b d] xs ys Step Tail IH];
    intros front Clean; [reflexivity|].
  unfold cell_advances in Step. cbn [fst snd] in Step. destruct Step as [<- Le].
  cbn [restore_cost restore_cells].
  rewrite (lookup_inside_stack _ _ _ _ (root_unshadowed _ _ _ _ Clean)),length_app,root_cost_exact.
  specialize (IH (front ++ [(a,c)])). rewrite <- app_assoc in IH. exact (f_equal
    (Nat.add (cell_distance (Some c) d)) (IH Clean)).
Qed.

Theorem inherited_cost : forall s t, live s -> linked_cells (kept_part s t) (inherited s t) ->
  restore_cost (memory s) (inherited s t) = length (restore_cells (kept_part s t) (inherited s t)).
Proof.
  intros * Live Links. pose proof (live_addresses _ _ Live) as Clean.
  rewrite (kept_part_split s t) in Clean. rewrite (kept_part_split s t) at 1.
  exact (link_restore_cost _ _ Links _ Clean).
Qed.

Theorem total_restore_cost : forall s t, live s -> live t ->
  linked_cells (kept_part s t) (inherited s t) ->
  restore_cost (memory s) (memory t) =
    generation_sum (new_part (next s) (memory t)) +
    length (restore_cells (kept_part s t) (inherited s t)).
Proof.
  intros * Start End Links. rewrite (boundary_partition _ _ End (next s)) at 1.
  rewrite restore_cost_app,(fresh_restore_cost _ _ Start (new_part_lower _ _)).
  f_equal. exact (inherited_cost _ _ Start Links).
Qed.

Lemma introduce_cost : forall a c, length (introduce_cell a c) = S (generation c).
Proof.
  intros a c. unfold introduce_cell. cbn [length]. rewrite root_cost_exact.
  unfold cell_distance. cbn [contents generation].
  now rewrite (proj2 (value_same_iff _ _) eq_refl),Nat.sub_0_r,Nat.max_0_r.
Qed.

Theorem fresh_program_cost : forall E n entries m,
  n <= m -> stacked m entries -> Forall (fun e => n <= fst e) entries ->
  length (construct_fresh E n m entries) = m - n + generation_sum entries.
Proof.
  intros E n entries. induction entries as [|[a c] rest IH];intros m Clock Live High.
  - cbn [construct_fresh generation_sum]. unfold wait_ticks. now rewrite List.repeat_length,Nat.add_0_r.
  - destruct Live as [Upper Below]. apply Forall_cons_iff in High as [Lower Tail].
    cbn [fst] in Lower. cbn [construct_fresh generation_sum].
    rewrite !length_app,(IH _ Lower Below Tail),introduce_cost.
    unfold wait_ticks. rewrite List.repeat_length. lia.
Qed.

Theorem boundary_script_cost : forall E s t, live s -> check_boundary s t = true ->
  length (boundary_script E s t) = history_cost s t.
Proof.
  intros * Live Check. apply boundary_parts in Check as (End & Clock & Links).
  unfold boundary_script,inherited_program,history_cost.
  rewrite !length_app,(retire_cost_exact _ _ Live Links),(total_restore_cost _ _ Live End Links).
  rewrite (fresh_program_cost E _ _ _ Clock (new_part_stacked _ _ End) (new_part_lower _ _)).
  lia.
Qed.
