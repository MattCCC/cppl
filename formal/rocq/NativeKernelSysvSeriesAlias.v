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
From CppL Require Import NativeKernelSysvSeriesCheck.
Import ListNotations.
Local Open Scope Z_scope.

Theorem zero_bank_bytes : byte_memory zero_bank.
Proof. unfold byte_memory,zero_bank,byte_value. intros;lia. Qed.

Theorem zero_bank_arguments : forall p q, stable_inputs p q zero_bank 0 0.
Proof.
  intros p q. split;[exact zero_bank_bytes|].
  split;[exact (bytes_decoded _ p zero_bank_bytes eq_refl)|exact (bytes_decoded _ q zero_bank_bytes eq_refl)].
Qed.

Theorem zero_replay : forall p q sites, Forall (usable_site p q) sites ->
  reproducible p q sites (List.repeat (encode_snapshot 0) (length sites)).
Proof.
  intros * U. pose proof (zero_bank_arguments p q) as I.
  destruct (sites_complete _ _ _ _ _ _ U I) as (last & H & _).
  exists zero_bank,0,0,last. exact (conj I H).
Qed.

Theorem alias_series_exact : forall p sites fs, Forall (usable_site p p) sites ->
  (reproducible p p sites fs <-> fs = List.repeat (encode_snapshot 0) (length sites)).
Proof.
  intros * U. split;[exact (alias_series _ _ _ U)|].
  intros ->. exact (zero_replay _ _ _ U).
Qed.

Definition check_series p q (sites : list call_site) fs :=
  if (p =? q)%Z then
    if list_eq_dec snapshot_eq fs (List.repeat (encode_snapshot 0) (length sites)) then true else false
  else check_observations sites fs.

Theorem check_series_alias : forall p sites fs,
  Forall (usable_site p p) sites ->
  (check_series p p sites fs = true <-> reproducible p p sites fs).
Proof.
  intros * U. unfold check_series. rewrite Z.eqb_refl,(alias_series_exact _ _ _ U).
  destruct (list_eq_dec _ _ _);intuition congruence.
Qed.

Theorem check_series_empty : forall p q fs,
  check_series p q [] fs = true <-> reproducible p q [] fs.
Proof.
  intros. destruct (Z.eqb_spec p q) as [->|NZ].
  - apply check_series_alias. constructor.
  - unfold check_series. rewrite (proj2 (Z.eqb_neq _ _) NZ).
    split.
    + destruct fs.
      * intro. exact (zero_replay p q [] (Forall_nil _)).
      * intro E. apply observations_decoded in E as (d & _ & Eq).
        unfold expected_fields,replay_count in Eq. destruct (in_kind _ _) in Eq;discriminate Eq.
    + exact (observations_complete _ _ _ _ (Forall_nil _)).
Qed.

Theorem check_series_exact : forall p q sites fs,
  separated p q \/ p=q -> Forall (usable_site p q) sites ->
  (check_series p q sites fs = true <-> reproducible p q sites fs).
Proof.
  intros * H U. destruct sites as [|site tail];[apply check_series_empty|].
  destruct (Z.eqb_spec p q) as [->|NZ];[exact (check_series_alias _ _ _ U)|].
  unfold check_series. rewrite (proj2 (Z.eqb_neq _ _) NZ).
  apply (observations_exact _ _ _ _ _ U). tauto.
Qed.
