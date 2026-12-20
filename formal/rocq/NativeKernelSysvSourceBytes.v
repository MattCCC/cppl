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

(* Observe a caller-provided byte bank directly. The root check
   concerns the entire pointer representation. *)
Definition zero_root b p := octets 8 b p = digits 8 0.

Theorem zero_root_exact : forall b p, byte_memory b -> (zero_root b p <-> pack b p = 0).
Proof.
  unfold zero_root,pack. intros * B. split.
  - intros ->. reflexivity.
  - intro Zero. pose proof (digits_spelled _ (octets_byte 8 b p B)) as Back.
    rewrite octets_length,Zero in Back. exact (eq_sym Back).
Qed.

Definition argument_bytes b p x :=
  zero_root b p /\ spells true (KI 128) (octets 16 b (p+16)) x.

Theorem bytes_read : forall b p x, byte_memory b -> field_fits p ->
  argument_bytes b p x -> pack b p = 0 /\ read_wide (pack b) p = x.
Proof.
  intros * B F [Root Data].
  exact (conj (proj1 (zero_root_exact _ _ B) Root) (field_value _ _ _ B F Data)).
Qed.

Theorem bytes_decoded : forall b p, byte_memory b -> zero_root b p ->
  argument_bytes b p (constant_at b p).
Proof. intros * B Z. exact (conj Z (constant_spells _ _ B)). Qed.

Theorem bytes_canonical : forall b p x, byte_memory b ->
  (argument_bytes b p x <-> zero_root b p /\ fits_i128 x /\ octets 16 b (p+16) = digits 16 x).
Proof.
  intros * B. split.
  - intros [Root [_ [_ [_ X]]]]. split;[exact Root|].
    change (x = read128 (octets 16 b (p+16))) in X. rewrite X.
    assert (K : bytes128 (octets 16 b (p+16))).
    { split;[now apply octets_byte|apply octets_length]. }
    exact (conj (read128_fits _ K) (eq_sym (read128_encode _ K))).
  - intros [Root [Fit Bytes]]. split;[exact Root|]. rewrite Bytes.
    pose proof (packed_difference x) as P.
    rewrite (convert_in_kind _ _ (proj2 (fits_i128_exact _) Fit)) in P. exact P.
Qed.

Theorem bytes_agree : forall b p x y, argument_bytes b p x -> argument_bytes b p y -> x = y.
Proof.
  intros * [_ [_ [_ [_ X]]]] [_ [_ [_ [_ Y]]]]. exact (eq_trans X (eq_sym Y)).
Qed.

Theorem raw_difference : forall b p q x y, byte_memory b -> field_fits p -> field_fits q ->
  argument_bytes b p x -> argument_bytes b q y ->
  field_difference (pack b) p q = x-y.
Proof.
  intros * B P Q X Y. unfold field_difference.
  rewrite (proj2 (bytes_read _ _ _ B P X)),(proj2 (bytes_read _ _ _ B Q Y)). reflexivity.
Qed.
