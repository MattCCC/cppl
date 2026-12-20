(* For an independent group every bounded rank plan succeeds, and
   the plans realize every permutation of the original edits. *)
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

Theorem selection_across : forall front y back, reorderable_edits (front ++ y::back) = true ->
  select_edit (length front) (front ++ y::back) = Some (y,front ++ back).
Proof.
  intros * Ready. apply select_edit_exact. exists front,back. repeat split.
  apply reorderable_edits_cut in Ready as [_ [_ All]].
  intros x Member. apply All; [exact Member|now left].
Qed.

Theorem selection_total : forall ops, reorderable_edits ops = true ->
  forall i, i < length ops -> exists y rest, select_edit i ops = Some (y,rest).
Proof.
  intros ops Ready i Lt. assert (SomeEdit : nth_error ops i <> None) by now apply nth_error_Some.
  destruct (nth_error ops i) as [y|] eqn:At; [|contradiction].
  apply nth_error_split in At as (front & back & -> & Eq).
  exists y,(front ++ back). replace i with (length front) by lia. now apply selection_across.
Qed.

Theorem selection_remaining : forall i ops y rest, reorderable_edits ops = true ->
  select_edit i ops = Some (y,rest) -> reorderable_edits rest = true.
Proof.
  intros * Ready Step.
  pose proof (reorderable_edits_permutation _ _ (selection_permutation _ _ _ _ Step) Ready) as Ordered.
  apply reorderable_edits_cons in Ordered. exact (proj2 Ordered).
Qed.

Theorem independent_plan_total : forall plan ops, reorderable_edits ops = true ->
  length plan = length ops -> ranks_in_range plan = true ->
  exists result, order_edits plan ops = Some result.
Proof.
  induction plan as [|i rest IH];intros ops Ready Size Range.
  - destruct ops;[now exists []|discriminate].
  - cbn [length] in Size. cbn [ranks_in_range] in Range.
    rewrite andb_true_iff,Nat.leb_le in Range. destruct Range as [Bound More].
    destruct (selection_total _ Ready i ltac:(lia)) as (y & tail & Choice).
    pose proof (selection_remaining _ _ _ _ Ready Choice) as Next.
    pose proof (proj2 (selection_size _ _ _ _ Choice)) as Count.
    destruct (IH tail Next ltac:(lia) More) as [result Run].
    exists (y::result). apply plan_step. now exists y,tail,result.
Qed.

Theorem independent_plan_iff : forall ops, reorderable_edits ops = true ->
  forall plan, (exists result, order_edits plan ops = Some result) <->
    length plan = length ops /\ ranks_in_range plan = true.
Proof.
  intros ops Ready plan. split.
  - intros [result Run]. exact (plan_well_formed _ _ _ Run).
  - intros [Size Range]. exact (independent_plan_total _ _ Ready Size Range).
Qed.

Theorem independent_plan_complete : forall result ops, reorderable_edits ops = true ->
  Permutation ops result -> exists plan, order_edits plan ops = Some result.
Proof.
  induction result as [|y result IH];intros ops Ready Perm.
  - apply Permutation_sym,Permutation_nil in Perm. subst ops. now exists [].
  - assert (Member : In y ops).
    { eapply Permutation_in; [exact (Permutation_sym Perm)|]. now left. }
    apply in_split in Member as (front & back & Eq). subst ops.
    pose proof (selection_across _ _ _ Ready) as Step.
    assert (Tail : Permutation (front ++ back) result).
    { apply (Permutation_cons_inv (a:=y)). eapply Permutation_trans; [|exact Perm].
      exact (Permutation_sym (selection_permutation _ _ _ _ Step)). }
    destruct (IH _ (selection_remaining _ _ _ _ Ready Step) Tail) as [plan Run].
    exists (length front::plan). apply plan_step. now exists y,(front ++ back),result.
Qed.

Theorem independent_plan_orders : forall ops, reorderable_edits ops = true ->
  forall result, (exists plan, order_edits plan ops = Some result) <-> Permutation ops result.
Proof.
  intros ops Ready result. split.
  - intros [plan Run]. exact (plan_permutation _ _ _ Run).
  - now apply independent_plan_complete.
Qed.
