(* First retire the released prefix, then replay each surviving cell's
   mutation history while leaving every other cell in place. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs.
From CppL Require Import NativeKernelBoundaryKeys.
From CppL Require Import NativeKernelRootRewrite NativeKernelLinkedCells.
Import ListNotations.
Local Open Scope nat_scope.

Definition retire_cells (M : heap) := map (fun e => LeaveScope (fst e)) M.

Fixpoint restore_cells (old final : heap) :=
  match old, final with
  | (a,c)::xs, (_,d)::ys => rewrite_root a c d ++ restore_cells xs ys
  | _,_ => []
  end.

Theorem retire_prefix : forall dropped kept n,
  replay_caller (State (dropped ++ kept) n) (retire_cells dropped) = Some (State kept n).
Proof.
  induction dropped as [|[a c] rest IH]; intros kept n; [reflexivity|].
  unfold retire_cells in *. cbn [map app fst replay_caller caller_step release memory next].
  rewrite Nat.eqb_refl. apply IH.
Qed.

Theorem retire_only : forall dropped kept n final,
  replay_caller (State (dropped ++ kept) n) (retire_cells dropped ++ final) =
    replay_caller (State kept n) final.
Proof.
  induction dropped as [|[a c] rest IH]; intros kept n final; [reflexivity|].
  unfold retire_cells in *. cbn [map app fst replay_caller caller_step release memory next].
  rewrite Nat.eqb_refl. apply IH.
Qed.

Theorem replay_retired : forall s t,
  replay_caller s (retire_cells (removed_part s t)) = Some (State (kept_part s t) (next s)).
Proof.
  intros [M n] t.
  pose proof (kept_part_split (State M n) t) as Eq. cbn [memory] in Eq.
  rewrite Eq at 1. apply retire_prefix.
Qed.

Lemma root_unshadowed : forall front a c tail,
  NoDup (map fst (front ++ (a,c)::tail : heap)) -> ~ In a (map fst front).
Proof.
  intros * Clean. rewrite map_app in Clean. cbn [map fst] in Clean.
  pose proof (NoDup_remove_2 _ _ _ Clean) as Miss.
  intro Hit. apply Miss. apply in_or_app. now left.
Qed.

Theorem restore_cells_correct : forall old final, linked_cells old final ->
  forall front n, NoDup (map fst (front ++ old)) ->
  replay_caller (State (front ++ old) n) (restore_cells old final) =
    Some (State (front ++ final) n).
Proof.
  intros old final Linked. induction Linked as [|[a c] [b d] xs ys Step Rest IH];
    intros front n Distinct;[reflexivity|].
  unfold cell_advances in Step. cbn [fst snd] in Step. destruct Step as [<- Le].
  cbn [restore_cells]. apply replay_caller_split.
  exists (State (front ++ (a,d)::xs) n). split.
  - exact (rewrite_root_correct _ _ _ _ _ _ (root_unshadowed _ _ _ _ Distinct) Le).
  - assert (Clean : NoDup (map fst ((front ++ [(a,d)]) ++ xs))).
    { rewrite <- app_assoc,map_app. rewrite map_app in Distinct. exact Distinct. }
    specialize (IH _ n Clean). rewrite <- !app_assoc in IH. exact IH.
Qed.

Theorem replay_inherited : forall s t, live s -> linked_cells (kept_part s t) (inherited s t) ->
  replay_caller (State (kept_part s t) (next s))
    (restore_cells (kept_part s t) (inherited s t)) = Some (State (inherited s t) (next s)).
Proof.
  intros * Live Links.
  pose proof (replay_retired s t) as Dropped.
  pose proof (replay_caller_follow _ _ _ Dropped _ (Idle s)) as Past.
  pose proof (proj1 (proj2 (history_progress _ _ Past Live))) as StillLive.
  exact (restore_cells_correct _ _ Links [] _ (live_addresses _ _ StillLive)).
Qed.

Definition inherited_program s t :=
  retire_cells (removed_part s t) ++ restore_cells (kept_part s t) (inherited s t).

Theorem inherited_program_correct : forall s t, live s ->
  linked_cells (kept_part s t) (inherited s t) ->
  replay_caller s (inherited_program s t) = Some (State (inherited s t) (next s)).
Proof.
  intros * Live Links. unfold inherited_program. apply replay_caller_split.
  exists (State (kept_part s t) (next s)).
  exact (conj (replay_retired _ _) (replay_inherited _ _ Live Links)).
Qed.
