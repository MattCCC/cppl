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
From CppL Require Import NativeKernelSysvCuts.
Import ListNotations.
Local Open Scope Z_scope.

Theorem stop_fields_unique : forall s a e t b f z ok,
  stop_observation s a e z ok -> stop_observation t b f z ok ->
  observe_fields s a e = observe_fields t b f.
Proof.
  intros s a [pc v|pc out] t b [ip w|ip res] z ok [_ [A B]] [_ [C D]].
  - exact (f_equal ErrorField (equal_signed128 _ _ _ B D)).
  - rewrite A in C. discriminate.
  - rewrite A in C. discriminate.
  - exact (f_equal StoredFields (same_return_bytes _ _ _ _ _ _ B D)).
Qed.

Theorem fields_from_stop : forall s a e d, difference_fits d ->
  stop_observation s a e (convert (KI 128) d) (in_kind (KI 128) d) ->
  observe_fields s a e = encode_snapshot d.
Proof.
  intros * Bound Hit.
  destruct (layout_onto 256 512 768 1024 d eq_refl Bound) as (f & F).
  exact (eq_trans (stop_fields_unique _ _ _ _ _ _ _ _ Hit (recorded_value _ _ _ _ F))
    (snapshot_exact _ _ _ _ F)).
Qed.

Local Opaque replay_machine.

Theorem machine_fields : forall s p q dst tls m r e,
  placed_arguments s p q dst -> data_words m -> data_words r -> word (tls 40) ->
  replay_machine tls (caller_frame s p q dst m r) = Some (CompletedBlock e) ->
  observe_fields s dst (as_stop e) = encode_snapshot (field_difference m p q).
Proof.
  intros * P M R G Run. apply fields_from_stop.
  - unfold field_difference. apply difference_range;apply fits_i128_exact;apply wide_range;apply M.
  - destruct (replay_classified _ _ _ _ _ _ _ _ P M R G Run) as [_ [_ Exit]].
    exact (exit_observation _ _ _ _ _ _ _ Exit).
Qed.

Theorem raw_fields : forall s p q dst tls b r x y e,
  placed_arguments s p q dst -> byte_memory b -> data_words r -> word (tls 40) ->
  argument_bytes b p x -> argument_bytes b q y ->
  replay_bytes s p q dst tls b r = Some (CompletedBlock e) ->
  observe_fields s dst (as_stop e) = encode_snapshot (x-y).
Proof.
  intros * P B R G X Y E. unfold replay_bytes in E. rewrite <- (raw_difference _ _ _ _ _ B
    (placement_left _ _ _ _ P) (placement_right _ _ _ _ P) X Y).
  exact (machine_fields s p q dst tls (pack b) r e P (pack_words _ B) R G E).
Qed.

Theorem raw_answer : forall s p q dst tls b r x y e,
  placed_arguments s p q dst -> byte_memory b -> data_words r -> word (tls 40) ->
  argument_bytes b p x -> argument_bytes b q y ->
  replay_bytes s p q dst tls b r = Some (CompletedBlock e) ->
  recover_fields (observe_fields s dst (as_stop e)) = x-y.
Proof.
  intros * P B R G X Y E. unfold replay_bytes in E.
  rewrite fields_decode,<- (raw_difference _ _ _ _ _ B
    (placement_left _ _ _ _ P) (placement_right _ _ _ _ P) X Y).
  exact (replay_answer s p q dst tls (pack b) r e P (pack_words _ B) R G E).
Qed.
