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
Import ListNotations.
Local Open Scope Z_scope.

Theorem centered_convert : forall d, convert (KI 128) d = centered 128 d.
Proof.
  intros. unfold convert. destruct (in_kind (KI 128) d) eqn:E; [|reflexivity].
  apply fits_i128_exact in E. unfold fits_i128 in E. unfold centered.
  pose proof (Z.mod_pos_bound d (2^128) ltac:(lia)).
  pose proof (Z.div_mod d (2^128) ltac:(lia)).
  destruct (Z.ltb_spec (d mod 2^128) (2^(128-1)));lia.
Qed.

Theorem packed_difference : forall d, spells true (KI 128) (digits 16 d) (convert (KI 128) d).
Proof.
  intros. split; [apply digits_bytes|]. rewrite digits_length. split;[reflexivity|].
  split;[lia|]. rewrite spelled_digits,centered_convert. reflexivity.
Qed.

Theorem packed_root : spells true (KU 64) (digits 8 0) 0.
Proof. split;[apply digits_bytes|]. split;reflexivity. Qed.

Theorem packed_flag : spells true KBool [1] 1.
Proof.
  split;[repeat constructor;unfold byte_value;lia|].
  split;[reflexivity|]. split;[reflexivity|]. change (1<2). lia.
Qed.

Definition encode_snapshot d :=
  if in_kind (KI 128) d then StoredFields (digits 8 0,digits 16 d,[1])
  else ErrorField (digits 16 d).

Theorem snapshot_exact : forall s a e d,
  recorded_difference s a e d -> observe_fields s a e = encode_snapshot d.
Proof.
  intros s a [pc v|pc out] d H.
  - pose proof (recorded_value _ _ _ _ H) as [_ [Bad Data]].
    unfold encode_snapshot. rewrite Bad.
    exact (f_equal ErrorField (equal_signed128 _ _ _ Data (packed_difference d))).
  - pose proof (recorded_value _ _ _ _ H) as [_ [Good [Root [Data Tag]]]].
    unfold encode_snapshot. rewrite Good. unfold observe_fields,value_bytes.
    rewrite (equal_unsigned64 _ _ _ Root packed_root),
      (equal_signed128 _ _ _ Data (packed_difference d)),(equal_boolean _ _ _ Tag packed_flag).
    reflexivity.
Qed.
