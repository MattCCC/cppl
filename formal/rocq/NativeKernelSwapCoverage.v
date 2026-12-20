(* The swap witness is complete for permutations inside an independent
   block, and can be lifted past unrelated instructions on either side. *)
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
Import ListNotations.
Local Open Scope nat_scope.

Theorem swap_in_context : forall i xs ys, swap_edit i xs = Some ys ->
  forall prefix suffix, swap_edit (length prefix + i) (prefix ++ xs ++ suffix) =
    Some (prefix ++ ys ++ suffix).
Proof.
  intros * Step prefix suffix. apply swap_edit_exact in Step as (front & a & b & tail & Size & -> & -> & OK).
  apply swap_edit_exact. exists (prefix ++ front),a,b,(tail ++ suffix).
  rewrite length_app,Size. rewrite <- !app_assoc. auto.
Qed.

Theorem swaps_in_context : forall script xs ys, edit_swaps script xs = Some ys ->
  forall prefix suffix, edit_swaps (map (Nat.add (length prefix)) script)
    (prefix ++ xs ++ suffix) = Some (prefix ++ ys ++ suffix).
Proof.
  induction script as [|i rest IH];intros xs ys Run prefix suffix.
  - injection Run as <-. reflexivity.
  - cbn [edit_swaps] in Run. destruct (swap_edit i xs) as [mid|] eqn:Step;[|discriminate].
    cbn [map edit_swaps]. rewrite (swap_in_context _ _ _ Step). now apply IH.
Qed.

Theorem swaps_skip : forall script xs ys, edit_swaps script xs = Some ys ->
  forall x, edit_swaps (map S script) (x::xs) = Some (x::ys).
Proof.
  intros * Run x. pose proof (swaps_in_context _ _ _ Run [x] []) as Lifted.
  rewrite !app_nil_r in Lifted. exact Lifted.
Qed.

Theorem swaps_complete : forall xs ys, Permutation xs ys -> reorderable_edits xs = true ->
  exists script, edit_swaps script xs = Some ys.
Proof.
  intros xs ys P. induction P as [|x xs ys P IH|x y rest|xs ys zs One IH1 Two IH2];intro Ready.
  - now exists [].
  - apply reorderable_edits_cons in Ready as [_ Tail].
    destruct (IH Tail) as [script Run]. exists (map S script). now apply swaps_skip.
  - apply reorderable_edits_cons in Ready as [All Tail]. exists [0].
    cbn [edit_swaps swap_edit]. now rewrite (All x (or_introl eq_refl)).
  - destruct (IH1 Ready) as [left First].
    destruct (IH2 (reorderable_edits_permutation _ _ One Ready)) as [right Second].
    exists (left ++ right). apply edit_swaps_join. now exists ys.
Qed.

Theorem swaps_characterize : forall xs, reorderable_edits xs = true -> forall ys,
  (exists script, edit_swaps script xs = Some ys) <-> Permutation xs ys.
Proof.
  intros xs Ready ys. split.
  - intros [script Run]. exact (proj1 (edit_swaps_sound _ _ _ Run)).
  - intro Perm. exact (swaps_complete _ _ Perm Ready).
Qed.

Theorem swap_history : forall script xs ys, edit_swaps script xs = Some ys ->
  forall s t prefix suffix, check_history s (prefix ++ xs ++ suffix) t =
    check_history s (prefix ++ ys ++ suffix) t.
Proof.
  intros * Run s t prefix suffix. unfold check_history.
  pose proof (swaps_in_context _ _ _ Run prefix suffix) as Lifted.
  now rewrite (proj2 (edit_swaps_sound _ _ _ Lifted)).
Qed.

Theorem split_schedule : forall left right xs result,
  edit_swaps (left ++ right) xs = Some result ->
  exists! mid, edit_swaps left xs = Some mid /\ edit_swaps (rev right) result = Some mid.
Proof.
  intros * Run. apply edit_swaps_join in Run as (mid & First & Last). exists mid. split.
  - split;[exact First|now apply edit_swaps_reverse].
  - intros other [Eq _]. congruence.
Qed.

Theorem swap_preserves_cuts : forall script xs ys, edit_swaps script xs = Some ys ->
  forall q, place_frame q xs = place_frame q ys.
Proof.
  intros * Run q. pose proof (proj1 (edit_swaps_sound _ _ _ Run)) as Perm.
  apply Bool.eq_true_iff_eq. unfold place_frame. rewrite !forallb_forall.
  split; intros All x Hit; apply All.
  - exact (Permutation_in _ (Permutation_sym Perm) Hit).
  - exact (Permutation_in _ Perm Hit).
Qed.
