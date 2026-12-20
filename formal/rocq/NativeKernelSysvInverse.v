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
From CppL Require Import NativeKernelSysvRecorded.
From CppL Require Import NativeKernelSysvEndpoints.
From CppL Require Import NativeKernelSysvReachable NativeKernelSysvRelocation.
From CppL Require Import NativeKernelSysvCanonical.
Import ListNotations.
Local Open Scope Z_scope.

Definition snapshot_eq (a b : field_snapshot) : {a=b}+{a<>b}.
Proof. decide equality; repeat decide equality. Defined.

Definition snapshot_valid f :=
  let d := recover_fields f in
  (-(2^128) <? d) && (d <? 2^128) &&
  if snapshot_eq (encode_snapshot d) f then true else false.

Theorem snapshot_test : forall f, snapshot_valid f = true <->
  difference_fits (recover_fields f) /\ encode_snapshot (recover_fields f) = f.
Proof.
  unfold difference_fits,snapshot_valid. intro f.
  rewrite !andb_true_iff,!Z.ltb_lt.
  destruct (snapshot_eq (encode_snapshot (recover_fields f)) f); intuition congruence.
Qed.

Theorem snapshot_roundtrip : forall d, difference_fits d ->
  recover_fields (encode_snapshot d) = d.
Proof.
  intros * D. destruct (layout_onto 256 512 768 1024 d eq_refl D) as [e E].
  rewrite <- (snapshot_exact _ _ _ _ E). exact (fields_recover_recorded _ _ _ _ E).
Qed.

Theorem snapshot_valid_encoded : forall d, difference_fits d -> snapshot_valid (encode_snapshot d) = true.
Proof.
  intros * D. apply snapshot_test. rewrite (snapshot_roundtrip _ D). auto.
Qed.

Theorem snapshot_valid_observed : forall s a e d,
  recorded_difference s a e d -> snapshot_valid (observe_fields s a e) = true.
Proof.
  intros * H. rewrite (snapshot_exact _ _ _ _ H).
  exact (snapshot_valid_encoded _ (recorded_bound _ _ _ _ H)).
Qed.

Theorem snapshot_inverse : forall f, snapshot_valid f = true <->
  exists! d, difference_fits d /\ encode_snapshot d = f.
Proof.
  intro f. split.
  - rewrite snapshot_test. intro H. exists (recover_fields f). split; [assumption|].
    intros d [D <-]. apply snapshot_roundtrip. exact D.
  - intros (d & [D <-] & _). apply snapshot_valid_encoded. exact D.
Qed.
