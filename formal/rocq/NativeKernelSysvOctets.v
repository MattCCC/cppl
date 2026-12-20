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
Import ListNotations.
Local Open Scope Z_scope.

Definition bytes128 bs := Forall byte_value bs /\ length bs = 16%nat.
Definition read128 bs := signed_value 128 (spelled bs).

Theorem read128_fits : forall bs, bytes128 bs -> fits_i128 (read128 bs).
Proof.
  intros * [B Len]. pose proof (spelled_range _ B) as R. rewrite Len in R.
  change (0 <= spelled bs < 2^128) in R. unfold read128,signed_value,fits_i128.
  destruct (Z.ltb_spec (spelled bs) (2^(128-1)));lia.
Qed.

Theorem read128_signed : forall bs, bytes128 bs -> spells true (KI 128) bs (read128 bs).
Proof.
  intros * [B Len]. split;[exact B|]. rewrite Len. split;[reflexivity|]. split;[lia|reflexivity].
Qed.

Theorem read128_encode : forall bs, bytes128 bs -> digits 16 (read128 bs) = bs.
Proof.
  intros * B. pose proof (packed_difference (read128 bs)) as P.
  rewrite (convert_in_kind _ _ (proj2 (fits_i128_exact _) (read128_fits _ B))) in P.
  exact (equal_signed128 _ _ _ P (read128_signed _ B)).
Qed.

Theorem read128_zero : forall bs, bytes128 bs -> (read128 bs = 0 <-> bs = digits 16 0).
Proof.
  intros * B. split;[intro Zero;rewrite <- (read128_encode _ B),Zero; reflexivity|].
  intros ->. reflexivity.
Qed.

Theorem payload_mod : forall d z, d mod 2^128 = z mod 2^128 ->
  digits 16 d = digits 16 z.
Proof.
  intros * Eq. apply spelled_same_bytes; try apply digits_bytes.
  - now rewrite !digits_length.
  - rewrite !spelled_digits. exact Eq.
Qed.

Theorem payload_advance : forall d, digits 16 (d+2^128) = digits 16 d.
Proof.
  intro d. apply payload_mod. replace (d+2^128) with (d+1*2^128) by lia.
  apply Z.mod_add. lia.
Qed.

Theorem payload_retreat : forall d, digits 16 (d-2^128) = digits 16 d.
Proof.
  intro d. apply payload_mod. replace (d-2^128) with (d+(-1)*2^128) by lia.
  apply Z.mod_add. lia.
Qed.
