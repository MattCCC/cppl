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
Import ListNotations.
Local Open Scope Z_scope.

Definition check_observations (sites : list call_site) (fs : list field_snapshot) :=
  match fs with
  | [] => match sites with [] => true | _ => false end
  | f::_ => snapshot_valid f &&
      if list_eq_dec snapshot_eq fs (expected_fields (recover_fields f) sites) then true else false
  end.

Theorem expected_head : forall site tail d,
  hd_error (expected_fields d (site::tail)) = Some (encode_snapshot d).
Proof.
  intros. unfold expected_fields,replay_count. destruct (in_kind _ _);reflexivity.
Qed.

Theorem expected_possible : forall sites d, difference_fits d ->
  check_observations sites (expected_fields d sites) = true.
Proof.
  intros [|site tail] d D.
  { unfold expected_fields,replay_count. destruct (in_kind _ _);reflexivity. }
  pose proof (expected_head site tail d) as Head.
  destruct (expected_fields d (site::tail)) as [|f rest] eqn:E;[discriminate Head|].
  injection Head as ->. unfold check_observations.
  rewrite (snapshot_valid_encoded _ D),(snapshot_roundtrip _ D).
  destruct (list_eq_dec _ _ _) as [|NE];[reflexivity|]. exfalso. apply NE. symmetry. exact E.
Qed.

Theorem observations_decoded : forall sites fs,
  check_observations sites fs = true ->
  exists d, difference_fits d /\ fs = expected_fields d sites.
Proof.
  intros sites [|f rest].
  - destruct sites;[|discriminate]. intros _. exists 0. split;[unfold difference_fits;lia|reflexivity].
  - unfold check_observations. rewrite andb_true_iff,snapshot_test.
    intros [[D _] Eq]. exists (recover_fields f). split;[exact D|].
    destruct (list_eq_dec _ _ _) as [Same|] in Eq;[exact Same|discriminate].
Qed.

Theorem observations_complete : forall p q sites fs,
  Forall (usable_site p q) sites -> reproducible p q sites fs -> check_observations sites fs = true.
Proof.
  intros * U R. destruct (reproduced_shape _ _ _ _ U R) as (d & D & ->).
  exact (expected_possible sites d D).
Qed.

Theorem observations_sound : forall s p q dst sites fs,
  independent_layout s p q dst = true -> Forall (usable_site p q) sites ->
  check_observations sites fs = true -> reproducible p q sites fs.
Proof.
  intros * L U E. apply (proj2 (reproducible_exact _ _ _ _ _ _ L U)).
  exact (observations_decoded _ _ E).
Qed.

Theorem site_independent : forall site p q, usable_site p q site -> separated p q ->
  independent_layout (stack_at site) p q (output_at site) = true.
Proof.
  intros * [P [Clear _]] Sep. unfold independent_layout,output_excludes in *.
  rewrite (proj2 (check_placement_spec _ _ _ _) P),(proj2 (separate_inputs_spec _ _) Sep).
  rewrite andb_true_r. exact Clear.
Qed.

Theorem observations_exact : forall p q site tail fs,
  Forall (usable_site p q) (site::tail) -> separated p q ->
  (check_observations (site::tail) fs = true <-> reproducible p q (site::tail) fs).
Proof.
  intros * U Sep. split.
  - exact (observations_sound _ _ _ _ _ _ (site_independent _ _ _ (Forall_inv U) Sep) U).
  - exact (observations_complete _ _ _ _ U).
Qed.
