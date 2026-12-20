(* Relative order of writes on the ancestry of a particular subobject.
   The projection retains every scope operation and service request. *)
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

Fixpoint above_path p q :=
  match p,q with
  | [],_ => true
  | _::_,[] => false
  | a::ps,b::qs => step_same a b && above_path ps qs
  end.

Theorem above_path_exact : forall p q, above_path p q = true <-> exists suffix, q = p ++ suffix.
Proof.
  induction p as [|a p IH];intros q.
  - split;[now exists q|reflexivity].
  - destruct q as [|b q];[split;[discriminate|intros [tail Bad];discriminate]|].
    cbn [above_path]. rewrite andb_true_iff,step_same_iff,IH. split.
    + intros [-> [suffix ->]]. now exists suffix.
    + intros [tail Eq]. injection Eq as E F. split;[congruence|now exists tail].
Qed.

Theorem common_descendant : forall p q r, above_path p r = true -> above_path q r = true ->
  divergent p q = false.
Proof.
  induction p as [|a p IH]; intros q r A B;[reflexivity|].
  destruct q as [|b q];[reflexivity|]. destruct r as [|c r];[discriminate|].
  cbn [above_path] in A,B. rewrite andb_true_iff,step_same_iff in A,B.
  destruct A as [-> P]. destruct B as [-> Q]. cbn [divergent].
  rewrite (proj2 (step_same_iff c c) eq_refl). exact (IH _ _ P Q).
Qed.

Definition ancestor_edit place op :=
  match op with
  | ChangeObject _ p _ => Nat.eqb (root p) (root place) && above_path (path p) (path place)
  | _ => true
  end.

Theorem ancestor_ordered : forall place a b,
  ancestor_edit place a = true -> ancestor_edit place b = true ->
  independent_edits a b = false.
Proof.
  intros place [| |x p u|] [| |y q w|] A B;try reflexivity.
  cbn [ancestor_edit] in A,B. rewrite andb_true_iff,Nat.eqb_eq in A,B.
  destruct A as [Root P]. destruct B as [Other Q].
  unfold independent_edits,misses_place. rewrite Root,Other,Nat.eqb_refl,(common_descendant _ _ _ P Q).
  now rewrite andb_false_r.
Qed.

Lemma projection_swap : forall keep : caller_instruction -> bool,
  (forall a b, keep a = true -> keep b = true -> independent_edits a b = false) ->
  forall i ops result, swap_edit i ops = Some result -> filter keep ops = filter keep result.
Proof.
  intros keep Dep i ops result Step.
  apply swap_edit_exact in Step as (front & a & b & tail & _ & -> & -> & Indep).
  rewrite !filter_app. cbn [filter]. destruct (keep a) eqn:A,(keep b) eqn:B;
    try reflexivity. rewrite (Dep _ _ A B) in Indep. discriminate.
Qed.

Theorem projection_script : forall keep : caller_instruction -> bool,
  (forall a b, keep a = true -> keep b = true -> independent_edits a b = false) ->
  forall script ops result, edit_swaps script ops = Some result -> filter keep ops = filter keep result.
Proof.
  intros keep Dep script. induction script as [|i rest IH];intros ops result Run.
  - now injection Run as <-.
  - cbn [edit_swaps] in Run. destruct (swap_edit i ops) as [mid|] eqn:Step; [|discriminate].
    rewrite (projection_swap keep Dep _ _ _ Step). now apply IH.
Qed.

Theorem edit_projection : forall plan ops result, order_edits plan ops = Some result ->
  forall p, filter (ancestor_edit p) ops = filter (ancestor_edit p) result.
Proof.
  intros * Run p.
  exact (projection_script _ (ancestor_ordered p) _ _ _ (plan_compiled _ _ _ Run)).
Qed.

Theorem projection_obstruction : forall ops result p,
  filter (ancestor_edit p) ops <> filter (ancestor_edit p) result ->
  forall plan, order_edits plan ops <> Some result.
Proof. intros * Diff plan Run. exact (Diff (edit_projection _ _ _ Run p)). Qed.
