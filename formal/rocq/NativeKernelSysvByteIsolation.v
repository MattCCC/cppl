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
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque replay_machine.

Section Completed.
  Variables s p q dst : Z.
  Variables tls b r : bank.
  Variable e : direct_exit.
  Hypothesis Place : placed_arguments s p q dst.
  Hypothesis Bytes : byte_memory b.
  Hypothesis Regs : data_words r.
  Hypothesis Guard : word (tls 40).
  Hypothesis Trace : replay_bytes s p q dst tls b r = Some (CompletedBlock e).

  Theorem replay_roots : pack b p = 0 /\ pack b q = 0.
  Proof.
    exact (proj1 (completed_iff _ _ _ _ _ _ _ Place (pack_words _ Bytes) Regs Guard)
      (ex_intro _ e Trace)).
  Qed.

  Theorem replay_untouched : forall a, beyond_frames s a -> untouched_result dst a ->
    last_bytes (as_stop e) a = b a.
  Proof.
    intros * Beyond Outside. destruct replay_roots as [X Y].
    rewrite (last_bytes_frame _ _ _ _ _ _ _ _ Place (pack_words _ Bytes) Regs Guard X Y
      (replay_observed s p q dst tls (pack b) r e Trace) a Beyond Outside).
    exact (original_byte _ _ Bytes).
  Qed.

  Theorem replay_padding : forall a,
    dst+8 <= a < dst+16 \/ dst+32 <= a < dst+48 \/ dst+49 <= a < dst+64 ->
    last_bytes (as_stop e) a = b a.
  Proof.
    intros * Padding. destruct replay_roots as [X Y].
    rewrite (destination_padding _ _ _ _ _ _ _ _ Place (pack_words _ Bytes) Regs Guard X Y
      (replay_observed s p q dst tls (pack b) r e Trace) a Padding).
    exact (original_byte _ _ Bytes).
  Qed.

  Theorem replay_arguments : output_excludes dst p q = true ->
    octets 32 (last_bytes (as_stop e)) p = octets 32 b p /\
    octets 32 (last_bytes (as_stop e)) q = octets 32 b q.
  Proof.
    intro Clear. destruct replay_roots as [X Y].
    pose proof (preserved_inputs _ _ _ _ _ _ _ _ Place Clear (pack_words _ Bytes) Regs Guard X Y
      (replay_observed s p q dst tls (pack b) r e Trace)) as K.
    rewrite !unpack_octets in K by exact Bytes. exact K.
  Qed.
End Completed.

Theorem replay_error_frame : forall s p q dst tls b r pc v,
  placed_arguments s p q dst -> byte_memory b -> data_words r -> word (tls 40) ->
  replay_bytes s p q dst tls b r = Some (CompletedBlock (TakenOverflow pc v)) ->
  forall a, beyond_frames s a -> view (mem v) a = b a.
Proof.
  intros * P B R G E a Beyond.
  destruct (replay_roots _ _ _ _ _ _ _ _ P B R G E) as [X Y].
  rewrite (overflow_machine_frame s p q dst tls (pack b) r pc v P (pack_words _ B) R G X Y
    (replay_observed s p q dst tls (pack b) r (TakenOverflow pc v) E) a Beyond).
  exact (original_byte _ _ B).
Qed.
