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
Import ListNotations.
Local Open Scope Z_scope.

Definition replay_count d sites :=
  if in_kind (KI 128) d then length (sites : list call_site) else Nat.min 1 (length sites).

Definition expected_fields d sites :=
  List.repeat (encode_snapshot d) (replay_count d sites).

Local Opaque replay_machine call_at_site.

Theorem sites_complete : forall p q x y sites b, Forall (usable_site p q) sites ->
  stable_inputs p q b x y ->
  exists last, replay_sites p q b sites = Some (expected_fields (x-y) sites,last) /\
    preserved_bytes p q b last /\ stable_inputs p q last x y.
Proof.
  intros * U I. unfold expected_fields,replay_count.
  destruct (in_kind (KI 128) (x-y)) eqn:Ok.
  - exact (sites_normal _ _ _ _ _ _ U I (proj1 (fits_i128_exact _) Ok)).
  - destruct sites as [|site tail].
    + exists b. split;[reflexivity|]. exact (conj (conj (proj1 I) (conj eq_refl eq_refl)) I).
    + assert (Bad : ~fits_i128 (x-y)) by (rewrite <- fits_i128_exact,Ok;discriminate).
      exact (sites_error _ _ _ _ _ tail _ (Forall_inv U) I Bad).
Qed.

Theorem sites_readout : forall p q x y sites b fields last,
  Forall (usable_site p q) sites -> stable_inputs p q b x y ->
  replay_sites p q b sites = Some (fields,last) ->
  fields = expected_fields (x-y) sites /\
    preserved_bytes p q b last /\ stable_inputs p q last x y.
Proof.
  intros * U I H. destruct (sites_complete _ _ _ _ _ _ U I) as (n & Run & Post).
  rewrite H in Run. injection Run as -> ->. exact (conj eq_refl Post).
Qed.

Theorem sites_length : forall p q x y sites b fields last,
  Forall (usable_site p q) sites -> stable_inputs p q b x y ->
  replay_sites p q b sites = Some (fields,last) ->
  length fields = replay_count (x-y) sites.
Proof.
  intros * U I H. rewrite (proj1 (sites_readout _ _ _ _ _ _ _ _ U I H)).
  apply repeat_length.
Qed.

Theorem sites_all_fields : forall p q x y sites b fields last f,
  Forall (usable_site p q) sites -> stable_inputs p q b x y ->
  replay_sites p q b sites = Some (fields,last) -> In f fields ->
  snapshot_valid f = true /\ recover_fields f = x-y.
Proof.
  intros * U I H. rewrite (proj1 (sites_readout _ _ _ _ _ _ _ _ U I H)).
  unfold expected_fields. intro Member. apply repeat_spec in Member. subst f.
  destruct (site_range _ _ _ _ _ I) as [_ [_ D]].
  exact (conj (snapshot_valid_encoded _ D) (snapshot_roundtrip _ D)).
Qed.

Theorem sites_short_iff : forall p q x y sites b fields last,
  Forall (usable_site p q) sites -> stable_inputs p q b x y ->
  replay_sites p q b sites = Some (fields,last) ->
  ((length fields < length sites)%nat <-> (1 < length sites)%nat /\ ~fits_i128 (x-y)).
Proof.
  intros * U I H. rewrite (sites_length _ _ _ _ _ _ _ _ U I H),<- fits_i128_exact.
  unfold replay_count. destruct (in_kind (KI 128) (x-y));intuition (try discriminate; lia).
Qed.
