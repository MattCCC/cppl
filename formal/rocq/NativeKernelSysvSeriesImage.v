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

Definition reproducible p q sites fs :=
  exists b x y last, stable_inputs p q b x y /\
    replay_sites p q b sites = Some (fs,last).

Theorem layout_inputs : forall s p q dst d, independent_layout s p q dst = true ->
  difference_fits d -> exists b, stable_inputs p q b (left_endpoint d) (right_witness d).
Proof.
  intros * Place Bound. pose proof (endpoints_valid _ _ _ _ 0 _ Place (zero_bank_words 0) Bound) as V.
  exists (view (build_input s p q zero_bank 0 (left_endpoint d) (right_witness d))).
  exact (site_setup _ _ _ _ _ _ _ _ V zero_bank_words).
Qed.

Theorem reproduce_difference : forall s p q dst sites d,
  independent_layout s p q dst = true -> Forall (usable_site p q) sites ->
  difference_fits d -> reproducible p q sites (expected_fields d sites).
Proof.
  intros * Place U D. destruct (layout_inputs _ _ _ _ _ Place D) as [b I].
  destruct (sites_complete _ _ _ _ _ _ U I) as (last & H & _).
  rewrite endpoints_exact in H. exists b,(left_endpoint d),(right_witness d),last.
  exact (conj I H).
Qed.

Theorem reproduced_shape : forall p q sites fs, Forall (usable_site p q) sites ->
  reproducible p q sites fs -> exists d, difference_fits d /\ fs = expected_fields d sites.
Proof.
  intros * U (b & x & y & last & I & E). exists (x-y).
  exact (conj (proj2 (proj2 (site_range _ _ _ _ _ I)))
    (proj1 (sites_readout _ _ _ _ _ _ _ _ U I E))).
Qed.

Theorem reproducible_exact : forall s p q dst sites fs,
  independent_layout s p q dst = true -> Forall (usable_site p q) sites ->
  (reproducible p q sites fs <-> exists d, difference_fits d /\ fs = expected_fields d sites).
Proof.
  intros * Place U. split;[exact (reproduced_shape _ _ _ _ U)|].
  intros (d & D & ->). exact (reproduce_difference _ _ _ _ _ _ Place U D).
Qed.

Theorem alias_series : forall p sites fs, Forall (usable_site p p) sites ->
  reproducible p p sites fs -> fs = List.repeat (encode_snapshot 0) (length sites).
Proof.
  intros * U (b & x & y & last & I & E).
  rewrite (proj1 (sites_readout _ _ _ _ _ _ _ _ U I E)),(site_alias_zero _ _ _ _ I).
  reflexivity.
Qed.
