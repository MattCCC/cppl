From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Registers NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation NativeWideExact.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival.
From CppL Require Import NativeKernelSysvTargets NativeKernelSysvExit NativeKernelSysvInvocation NativeKernelSysvOperands NativeKernelSysvExact.
From CppL Require Import NativeKernelSysvBytes NativeKernelSysvEffects NativeKernelSysvObservation.
From CppL Require Import NativeKernelSysvFrameProof NativeKernelSysvIsolation.
From CppL Require Import NativeKernelSysvReadout.
From CppL Require Import NativeKernelSysvLayout NativeKernelSysvEncoding NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelSysvCompleteInputs NativeKernelSysvWrap.
From CppL Require Import NativeKernelSysvDifference NativeKernelSysvPayload.
From CppL Require Import NativeKernelSysvDirect.
From CppL Require Import NativeKernelSysvReplayEntry NativeKernelSysvFront NativeKernelSysvFollow.
From CppL Require Import NativeKernelSysvSimulator.
From CppL Require Import NativeKernelSysvDispatchKinds NativeKernelSysvInvocationReplay.
From CppL Require Import NativeKernelSysvRecorded NativeKernelSysvEndpoints NativeKernelSysvReachable NativeKernelSysvRelocation.
From CppL Require Import NativeKernelSysvCanonical NativeKernelSysvInverse NativeKernelSysvOctets NativeKernelSysvShape.
From CppL Require Import NativeKernelSysvVacancy NativeKernelSysvFeasible NativeKernelSysvSourceBytes.
From CppL Require Import NativeKernelSysvClassification NativeKernelSysvReplayExact.
From CppL Require Import NativeKernelSysvByteReplay.
From CppL Require Import NativeKernelSysvByteIsolation NativeKernelSysvResultMemory.
From CppL Require Import NativeKernelSysvRepeatBytes NativeKernelSysvCuts NativeKernelSysvByteFields.
From CppL Require Import NativeKernelSysvRepeatSite.
From CppL Require Import NativeKernelSysvReturnSite.
From CppL Require Import NativeKernelSysvReplaySites NativeKernelSysvSiteSetup.
From CppL Require Import NativeKernelSysvSeriesExact.
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque call_at_site replay_machine snapshot_at next_bytes.

Theorem sites_append : forall p q x y left right b fs middle gs last,
  Forall (usable_site p q) left -> stable_inputs p q b x y -> fits_i128 (x-y) ->
  replay_sites p q b left = Some (fs,middle) ->
  replay_sites p q middle right = Some (gs,last) ->
  replay_sites p q b (left++right) = Some (fs++gs,last).
Proof.
  intros p q x y left right b fs middle gs last U. revert b fs middle.
  induction U as [|site tail Good Use IH];intros b fs middle I F L R.
  - cbn [replay_sites] in L. injection L as <- <-. exact R.
  - destruct (returned_site _ _ _ _ _ _ Good I F) as (out & r & E & _).
    pose proof (stable_after_site _ _ _ _ _ _ _ Good I E) as Next.
    destruct (sites_normal _ _ _ _ _ _ Use Next F) as (m & Step & _).
    pose proof (sites_return_step _ _ _ _ _ _ _ _ _ E _ _ Step) as A.
    rewrite L in A. injection A as -> ->.
    exact (sites_return_step _ _ _ _ _ _ _ _ _ E _ _ (IH _ _ _ Next F Step R)).
Qed.

Theorem sites_error_absorbs : forall p q x y site b left right,
  usable_site p q site -> stable_inputs p q b x y -> ~fits_i128 (x-y) ->
  replay_sites p q b (site::left) = replay_sites p q b (site::right).
Proof.
  intros * U I F. destruct (error_site _ _ _ _ _ _ U I F) as (v & E & _).
  rewrite (sites_overflow_step _ _ _ _ left _ _ E),(sites_overflow_step _ _ _ _ right _ _ E).
  reflexivity.
Qed.

Theorem sites_split : forall p q x y left right b,
  Forall (usable_site p q) (left++right) -> stable_inputs p q b x y -> fits_i128 (x-y) ->
  exists middle last fs gs,
    replay_sites p q b left = Some (fs,middle) /\
    replay_sites p q middle right = Some (gs,last) /\
    replay_sites p q b (left++right) = Some (fs++gs,last) /\
    preserved_bytes p q b last.
Proof.
  intros * Use I F. apply Forall_app in Use as [L R].
  destruct (sites_complete _ _ _ _ _ _ L I) as (middle & A & X & Next).
  destruct (sites_complete _ _ _ _ _ _ R Next) as (last & B & Y & End).
  exists middle,last,(expected_fields (x-y) left),(expected_fields (x-y) right).
  exact (conj A (conj B (conj (sites_append _ _ _ _ _ _ _ _ _ _ _ L I F A B)
    (preserved_transitive _ _ _ _ _ X Y)))).
Qed.

Theorem sites_first : forall p q x y site tail b fs last,
  Forall (usable_site p q) (site::tail) -> stable_inputs p q b x y ->
  replay_sites p q b (site::tail) = Some (fs,last) ->
  hd_error fs = Some (encode_snapshot (x-y)).
Proof.
  intros * U I H. rewrite (proj1 (sites_readout _ _ _ _ _ _ _ _ U I H)).
  unfold expected_fields,replay_count. destruct (in_kind _ _);reflexivity.
Qed.
