From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
From CppL Require Import NativeKernelAllocationRetirement NativeKernelAllocationReconcile NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationSnapshot.
From CppL Require Import NativeKernelUniqueBase.
From CppL Require Import NativeKernelAddressEvent.
From CppL Require Import NativeKernelAddressLog NativeKernelDistinctBase.
From CppL Require Import NativeKernelNumberRecovery NativeKernelNumberStream.
From CppL Require Import NativeKernelGrantOrdinal.
From CppL Require Import NativeKernelGrantPosition NativeKernelGrantOccurrence NativeKernelAddressReuse.
From CppL Require Import NativeKernelOriginList.
From CppL Require Import NativeKernelOwnerOrigins NativeKernelLiveOrigin.
From CppL Require Import NativeKernelImageContinuation NativeKernelImagePositions NativeKernelReleaseOrigin NativeKernelTaggedTrace NativeKernelTagCompleteness NativeKernelLifetimeAudit NativeKernelAuditPositions.
From CppL Require Import NativeKernelAddressImage.
From CppL Require Import NativeKernelLifetimeSource NativeKernelOriginProtection NativeKernelLifetimeImage.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Theorem lifetime_update : forall raw positions events ids, label_owners raw positions = Some (events,ids) ->
  forall more updates last, audit_lifetimes (raw ++ more) = Some (events ++ updates,last) ->
  label_owners (raw ++ more) positions = Some (events ++ updates,ids).
Proof.
  intros * Step more updates last Valid. apply label_parts in Step as [_ Keys].
  apply label_parts. split;[now exists last|].
  unfold strip_origins. rewrite map_app. now apply owner_extension.
Qed.

Theorem lifetime_preservation : forall E low under owners raw positions data im extra,
  lifetime_image E low under owners raw positions data = Some (im,extra) ->
  forall more full last, audit_lifetimes (raw ++ more) = Some (full,last) ->
  (Forall (retains positions) more <->
    exists other, lifetime_image E low under owners (raw ++ more) positions data = Some (im,other)).
Proof.
  intros * Image more full last Valid.
  apply lifetime_image_exact in Image as (events & ids & Label & Read).
  destruct (proj1 (label_parts _ _ _ _) Label) as [[h Before] Keys].
  destruct (proj1 (lifetime_extension _ _ _ Before _ _ _) Valid) as (tail & -> & End).
  apply lifetimes_exact in End as [Tags _].
  unfold lifetime_image. rewrite (lifetime_update _ _ _ _ Label _ _ _ Valid).
  rewrite (retained_trace _ _ _ Tags _ _ Keys).
  exact (recorded_after _ _ _ _ _ _ _ _ _ _ _ Read (proj2 (lifetime_projection _ _ _ Valid))).
Qed.

Theorem lifetime_stable : forall E low under owners raw positions data im extra,
  lifetime_image E low under owners raw positions data = Some (im,extra) ->
  forall more next other,
  lifetime_image E low under owners (raw ++ more) positions data = Some (next,other) ->
  im = next /\ Forall (retains positions) more.
Proof.
  intros * Image more next other After.
  apply lifetime_image_exact in Image as (events & ids & Label & Read).
  apply lifetime_image_exact in After as (full & keys & End & View).
  destruct (proj1 (label_parts _ _ _ _) Label) as [[h Before] Keys].
  destruct (proj1 (proj1 (label_parts _ _ _ _) End)) as (last & Valid).
  destruct (proj1 (lifetime_extension _ _ _ Before _ _ _) Valid) as (tail & -> & Later).
  rewrite (lifetime_update _ _ _ _ Label _ _ _ Valid) in End.
  injection End as <-. apply lifetimes_exact in Later as [Tags _].
  rewrite (retained_trace _ _ _ Tags _ _ Keys).
  exact (image_snapshot _ _ _ _ _ _ _ _ _ _ _ _ Read View).
Qed.

Theorem lifetime_drop_reject : forall E low under owners raw positions data im extra,
  lifetime_image E low under owners raw positions data = Some (im,extra) ->
  forall more i addr, In i positions -> In (ReturnFrom i addr) more ->
  lifetime_image E low under owners (raw ++ more) positions data = None.
Proof.
  intros * Valid more i addr Selected Dropped.
  destruct (lifetime_image E low under owners (raw ++ more) positions data) as [[val blocks]|] eqn:After;
    [|reflexivity].
  pose proof (proj2 (lifetime_stable _ _ _ _ _ _ _ _ _ Valid _ _ _ After)) as Keep.
  rewrite Forall_forall in Keep. exfalso. exact (Keep _ Dropped Selected).
Qed.

Theorem lifetime_no_revival : forall E low under owners raw positions data im extra,
  lifetime_image E low under owners raw positions data = Some (im,extra) ->
  forall more, lifetime_image E low under owners (raw ++ more) positions data = None ->
  forall later, lifetime_image E low under owners ((raw ++ more) ++ later) positions data = None.
Proof.
  intros * Image more Lost later.
  destruct (lifetime_image E low under owners ((raw ++ more) ++ later) positions data)
    as [[next other]|] eqn:After;[|reflexivity].
  pose proof After as End. rewrite <- app_assoc in After.
  pose proof (proj2 (lifetime_stable _ _ _ _ _ _ _ _ _ Image _ _ _ After)) as Keep.
  apply Forall_app in Keep as [First _].
  apply lifetime_image_exact in End as (events & ids & Label & _).
  destruct (proj1 (proj1 (label_parts _ _ _ _) Label)) as (last & Run).
  destruct (lifetime_cut _ _ _ Run (raw ++ more) later eq_refl) as (xs & ys & mid & _ & Head & _).
  destruct (proj1 (lifetime_preservation _ _ _ _ _ _ _ _ _ Image _ _ _ Head) First) as [v Present].
  congruence.
Qed.
