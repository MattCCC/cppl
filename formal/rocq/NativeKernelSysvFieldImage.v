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
From CppL Require Import NativeKernelSysvInverse.
From CppL Require Import NativeKernelSysvOctets.
From CppL Require Import NativeKernelSysvShape NativeKernelSysvVacancy NativeKernelSysvFeasible.
Import ListNotations.
Local Open Scope Z_scope.

Theorem reachable_success : forall s a root bs tag,
  possible_fields s a (StoredFields (root,bs,tag)) <->
  output_site s a /\ root = digits 8 0 /\ bytes128 bs /\ tag = [1].
Proof.
  intros. rewrite possible_fields_exact,snapshot_shape_exact. reflexivity.
Qed.

Theorem reachable_error : forall s a bs, possible_fields s a (ErrorField bs) <->
  output_site s a /\ bytes128 bs /\ bs <> digits 16 0.
Proof.
  intros. rewrite possible_fields_exact,snapshot_shape_exact. cbn [field_shape].
  split;intros [Site [B NZ]].
  all: split;[exact Site|split;[exact B|]].
  - now rewrite <- (read128_zero _ B).
  - now rewrite (read128_zero _ B).
Qed.

Theorem stored_from_error : forall s a bs, possible_fields s a (ErrorField bs) ->
  possible_fields s a (StoredFields (digits 8 0,bs,[1])).
Proof. intros. rewrite reachable_success. rewrite reachable_error in *. tauto. Qed.

Theorem ambiguous_payload : forall s a bs,
  possible_fields s a (StoredFields (digits 8 0,bs,[1])) ->
  (possible_fields s a (ErrorField bs) <-> bs <> digits 16 0).
Proof. intros. rewrite reachable_error. rewrite reachable_success in *. tauto. Qed.

Theorem error_delta : forall bs, bytes128 bs ->
  Z.abs (recover_fields (ErrorField bs) -
    recover_fields (StoredFields (digits 8 0,bs,[1]))) = 2^128.
Proof.
  intros. cbn [recover_fields]. fold (read128 bs). destruct (Z.ltb_spec (read128 bs) 0);lia.
Qed.

Theorem success_unit : forall s a, output_site s a ->
  possible_fields s a (StoredFields (digits 8 0,digits 16 0,[1])) /\
  ~ possible_fields s a (ErrorField (digits 16 0)).
Proof.
  intros. rewrite reachable_success,reachable_error.
  assert (B : bytes128 (digits 16 0)) by (split;[apply digits_bytes|apply digits_length]). tauto.
Qed.
