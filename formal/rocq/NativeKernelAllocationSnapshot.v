From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelAllocationReconcile NativeKernelAllocationCoverage
  NativeKernelAllocationRetirement NativeKernelAllocationImage NativeKernelAllocationFrame.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.

Theorem recorded_prefix : forall E low under owners log ids data im extra tail,
  recorded_image E low under owners (log ++ tail) ids data = Some (im,extra) ->
  Forall (keeps ids) tail.
Proof.
  intros * Last.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Last) as [u [sel [End [Taken _]]]].
  unfold audit_events in End. apply replay_split in End as [h [Start Steps]].
  rewrite <- (proj1 (gather_partition _ _ _ _ Taken)).
  exact (still_live_not_dropped _ _ _ _ (audited_arena _ _ Start) Steps
    (selected_included _ _ _ _ Taken)).
Qed.

Theorem recorded_after : forall E low under owners log ids data im extra tail t,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events (log ++ tail) = Some t ->
  (Forall (keeps ids) tail <->
    exists more, recorded_image E low under owners (log ++ tail) ids data = Some (im,more)).
Proof.
  intros * Before After.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Before) as [h [xs [Start [Gather [-> [Read _]]]]]].
  assert (Steps : replay_events h tail = Some t).
  { unfold audit_events in *. rewrite replay_append,Start in After. exact After. }
  split.
  - intro Keep. destruct (proj1 (reservations_kept _ _ _ _ _ _ (audited_arena _ _ Start) Steps Gather) Keep)
      as [more Choose]. exists more. eapply recorded_complete; eassumption.
  - intros [more Last]. eapply recorded_prefix; eassumption.
Qed.

Theorem reject_released : forall E low under owners log ids data tail id addr,
  In id ids -> In (DropBlock id addr) tail ->
  recorded_image E low under owners (log ++ tail) ids data = None.
Proof.
  intros * Owned Drop.
  destruct (recorded_image E low under owners (log ++ tail) ids data) as [[im rest]|] eqn:Last;
    [|reflexivity].
  pose proof (recorded_prefix _ _ _ _ _ _ _ _ _ _ Last) as Kept.
  rewrite Forall_forall in Kept. exfalso. exact (Kept _ Drop Owned).
Qed.

Theorem image_snapshot : forall E low under owners log ids data im extra tail im' more,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  recorded_image E low under owners (log ++ tail) ids data = Some (im',more) ->
  im = im' /\ Forall (keeps ids) tail.
Proof.
  intros * Before After.
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ After) as [t [sel [End _]]].
  pose proof (recorded_prefix _ _ _ _ _ _ _ _ _ _ After) as Keep.
  destruct (proj1 (recorded_after _ _ _ _ _ _ _ _ _ _ _ Before End) Keep) as [more' Predicted].
  rewrite After in Predicted. now injection Predicted as -> ->.
Qed.

Theorem replay_preserves_owners : forall E low under owners log ids data im extra tail t,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events (log ++ tail) = Some t -> Forall (keeps ids) tail ->
  exists more, disjoint (allocations im ++ map snd more) /\
    recorded_image E low under owners (log ++ tail) ids data = Some (im,more).
Proof.
  intros * Before End Protected.
  destruct (proj1 (recorded_after _ _ _ _ _ _ _ _ _ _ _ Before End) Protected) as [more Read].
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Read) as [u [sel [_ [_ [_ [_ Safe]]]]]].
  exists more. auto.
Qed.
