From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableRotate NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelGrantOwnership.
From CppL Require Import NativeKernelGrantUnwind NativeKernelGrantPrefix.
From CppL Require Import NativeKernelAllocationSnapshot NativeKernelAllocationImage NativeKernelEventCosts NativeKernelIssuedGrants NativeKernelScopedRecovery.
From CppL Require Import NativeKernelOrderedTable.
From CppL Require Import NativeKernelSelectionFrame.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem reservations_order : forall E low under owners log ids data im extra h trace t local,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some h -> scoped_run h trace t local ->
  exists newer, active t = newer ++ active h /\ Permutation local newer /\
    recorded_image E low under owners (log ++ trace) ids data = Some (im,newer ++ extra).
Proof.
  intros * Image Log [Ok [Run Own]].
  destruct (recorded_inversion _ _ _ _ _ _ _ _ _ Image)
    as (before & selected & Start & Pick & -> & Read & _).
  rewrite Log in Start. injection Start as <-.
  destruct (active_selection _ _ _ _ _ _ Own Pick) as (newer & State & P & Choose).
  exists newer. split;[exact State|]. split;[exact P|].
  eapply recorded_complete;[|exact Choose|exact Read].
  unfold audit_events in *. now rewrite replay_append,Log.
Qed.

Theorem reservations_length : forall E low under owners log ids data im extra h trace t local,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some h -> scoped_run h trace t local ->
  forall more, recorded_image E low under owners (log ++ trace) ids data = Some (im,more) ->
    length more = length local + length extra /\
    length more + length trace = length extra + 2 * (serial t - serial h).
Proof.
  intros * Image Log Run more End.
  destruct (reservations_order _ _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run) as (newer & _ & P & Last).
  rewrite Last in End. injection End as <-. rewrite length_app,<- (Permutation_length P).
  pose proof (scoped_cost _ _ _ _ Run). lia.
Qed.

Theorem reservations_equal : forall E low under owners log ids data im extra h trace t local,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some h -> scoped_run h trace t local ->
  (recorded_image E low under owners (log ++ trace) ids data = Some (im,extra) <->
    local = []).
Proof.
  intros * Image Log Run. split.
  - intros End.
    pose proof (proj1 (reservations_length _ _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run _ End)).
    destruct local;[reflexivity|cbn [length] in *;lia].
  - intros ->. exact (scoped_recovery _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run).
Qed.

Theorem reservations_at_cut : forall E low under owners log ids data im extra h trace t local,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some h -> scoped_run h trace t local ->
  forall prefix suffix, trace = prefix ++ suffix ->
    exists mid newer, replay_events h prefix = Some mid /\
      active mid = newer ++ active h /\
      length newer + length prefix = 2 * (serial mid - serial h) /\
      length newer <= serial t - serial h /\
      recorded_image E low under owners (log ++ prefix) ids data = Some (im,newer ++ extra).
Proof.
  intros * Image Log Run prefix suffix Cut.
  destruct (scoped_prefix _ _ _ _ Run _ _ Cut) as (mid & held & Part & Clocks & Limit).
  destruct (reservations_order _ _ _ _ _ _ _ _ _ _ _ _ _ Image Log Part)
    as (newer & Live & P & Now).
  exists mid,newer. split;[exact (proj1 (proj2 Part))|]. split;[exact Live|].
  rewrite <- (Permutation_length P). exact (conj (proj1 (scoped_cost _ _ _ _ Part)) (conj Limit Now)).
Qed.

Theorem reservations_interval : forall E low under owners log ids data im extra h trace t local,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some h -> scoped_run h trace t local ->
  forall prefix suffix, trace = prefix ++ suffix ->
    exists more, recorded_image E low under owners (log ++ prefix) ids data = Some (im,more) /\
      length extra <= length more <= length extra + serial t - serial h.
Proof.
  intros * Image Log Run prefix suffix Cut.
  destruct (reservations_at_cut _ _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run _ _ Cut)
    as (mid & newer & _ & _ & _ & Limit & Now).
  exists (newer ++ extra). split;[exact Now|]. rewrite length_app.
  pose proof (serial_exact _ _ _ (proj1 (proj2 Run))). lia.
Qed.
