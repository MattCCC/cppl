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
Import ListNotations.
Local Open Scope Z_scope.

Theorem viewed_root : forall m p, field_fits p -> m p = 0 ->
  zero_root (view m) p.
Proof.
  intros * P X. unfold zero_root. rewrite (view_word m p (proj2 (fits_address _ P))),X. reflexivity.
Qed.

Theorem viewed_argument : forall m p x, field_fits p -> data_words m ->
  empty_operand m p x -> argument_bytes (view m) p x.
Proof.
  intros * P M [X <-]. exact (conj (viewed_root _ _ P X) (field_representation _ _ M P)).
Qed.

Theorem site_setup : forall s p q dst pc x y m,
  valid_setup s p q dst pc x y = true -> data_words m ->
  stable_inputs p q (view (build_input s p q m pc x y)) x y.
Proof.
  intros * V M. destruct (prepared_setup _ _ _ _ _ _ _ V m M) as (N & _ & L & H).
  destruct (proj1 (valid_setup_exact _ _ _ _ _ _ _) V) as [P _].
  exact (conj (viewed_bytes _) (conj (viewed_argument _ _ _ (placement_left _ _ _ _ P) N L)
    (viewed_argument _ _ _ (placement_right _ _ _ _ P) N H))).
Qed.

Theorem setup_usable : forall s p q dst pc x y tls r,
  valid_setup s p q dst pc x y = true -> data_words r -> word (tls 40) ->
  usable_site p q (Site s dst tls r).
Proof.
  intros * V R G. apply valid_setup_exact in V as (P & X & Y & _).
  assert (A : output_excludes dst p q = true) by (unfold output_excludes;now rewrite X,Y).
  exact (conj P (conj A (conj R G))).
Qed.

Theorem site_range : forall p q b x y, stable_inputs p q b x y ->
  fits_i128 x /\ fits_i128 y /\ difference_fits (x-y).
Proof.
  intros * [B [L H]]. apply (bytes_canonical _ _ _ B) in L as [_ [X _]].
  apply (bytes_canonical _ _ _ B) in H as [_ [Y _]].
  exact (conj X (conj Y (difference_range _ _ X Y))).
Qed.

Theorem site_alias_zero : forall p b x y, stable_inputs p p b x y -> x-y=0.
Proof. intros * [_ [X Y]]. rewrite (bytes_agree _ _ _ _ X Y). lia. Qed.

Theorem same_argument_return : forall p b x y site, usable_site p p site ->
  stable_inputs p p b x y -> exists pc out tr,
  call_at_site p p b site = Some (CompletedBlock (StoredExit pc out tr)).
Proof.
  intros * U I. apply (proj2 (site_return_exact _ _ _ _ _ _ U I)).
  rewrite (site_alias_zero _ _ _ _ I). unfold fits_i128. lia.
Qed.
