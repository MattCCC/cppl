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
From CppL Require Import NativeKernelSysvSeriesImage NativeKernelSysvSeriesAppend.
From CppL Require Import NativeKernelSysvSeriesCheck NativeKernelSysvSeriesAlias.
Import ListNotations.
Local Open Scope Z_scope.

Definition recover_series fs :=
  match fs with
  | [] => None
  | f::_ => Some (recover_fields f)
  end.

Theorem recover_expected : forall d site tail, difference_fits d ->
  recover_series (expected_fields d (site::tail)) = Some d.
Proof.
  intros * D. pose proof (expected_head site tail d) as Head.
  destruct (expected_fields d (site::tail)) as [|f rest];[discriminate Head|].
  injection Head as ->. exact (f_equal (@Some Z) (snapshot_roundtrip _ D)).
Qed.

Theorem series_decode : forall p q site tail b x y fs last,
  Forall (usable_site p q) (site::tail) -> stable_inputs p q b x y ->
  replay_sites p q b (site::tail) = Some (fs,last) ->
  recover_series fs = Some (x-y).
Proof.
  intros * U I Run. rewrite (proj1 (sites_readout _ _ _ _ _ _ _ _ U I Run)).
  exact (recover_expected _ _ _ (proj2 (proj2 (site_range _ _ _ _ _ I)))).
Qed.

Theorem check_series_inverse : forall p q site tail fs,
  separated p q \/ p=q -> Forall (usable_site p q) (site::tail) ->
  check_series p q (site::tail) fs = true ->
  exists! d, difference_fits d /\ fs = expected_fields d (site::tail).
Proof.
  intros * Sep U Good.
  pose proof (proj1 (check_series_exact _ _ _ _ Sep U) Good) as R.
  destruct (reproduced_shape _ _ _ _ U R) as (d & D & E).
  exists d. split;[exact (conj D E)|]. intros z [Z H].
  pose proof (recover_expected _ site tail D) as L. rewrite <- E,H,(recover_expected _ _ _ Z) in L.
  symmetry. now injection L.
Qed.

Theorem series_nonempty : forall p q site tail fs,
  Forall (usable_site p q) (site::tail) -> reproducible p q (site::tail) fs -> fs <> [].
Proof.
  intros * U (b & x & y & last & I & E) Empty.
  pose proof (series_decode _ _ _ _ _ _ _ _ _ U I E) as H. rewrite Empty in H. discriminate H.
Qed.

Theorem observations_relocated : forall p q site tail b x y fs last
    p' q' site' tail' b' x' y' gs final,
  Forall (usable_site p q) (site::tail) -> stable_inputs p q b x y ->
  replay_sites p q b (site::tail) = Some (fs,last) ->
  Forall (usable_site p' q') (site'::tail') -> stable_inputs p' q' b' x' y' ->
  replay_sites p' q' b' (site'::tail') = Some (gs,final) ->
  (fs = gs <-> x-y = x'-y' /\ (fits_i128 (x-y) -> length tail = length tail')).
Proof.
  intros * U I E V J F. split.
  - intros Same. pose proof (series_decode _ _ _ _ _ _ _ _ _ U I E) as L.
    rewrite Same,(series_decode _ _ _ _ _ _ _ _ _ V J F) in L.
    injection L as Eq. split;[symmetry;exact Eq|]. intro Fit.
    pose proof (sites_length _ _ _ _ _ _ _ _ U I E) as N.
    rewrite Same,(sites_length _ _ _ _ _ _ _ _ V J F),Eq in N.
    unfold replay_count in N. rewrite (proj2 (fits_i128_exact _) Fit) in N. now injection N.
  - intros [Eq Count]. rewrite (proj1 (sites_readout _ _ _ _ _ _ _ _ U I E)),
      (proj1 (sites_readout _ _ _ _ _ _ _ _ V J F)),<- Eq.
    unfold expected_fields,replay_count. destruct (in_kind _ _) eqn:T;[|reflexivity].
    cbn [length]. now rewrite (Count (proj1 (fits_i128_exact _) T)).
Qed.
