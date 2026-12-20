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
Import ListNotations.
Local Open Scope Z_scope.

Definition replay_bytes s p q dst tls b r :=
  replay_machine tls (caller_frame s p q dst (pack b) r).

Theorem byte_call_total : forall s p q dst tls b r,
  placed_arguments s p q dst -> byte_memory b -> data_words r -> word (tls 40) ->
  exists! result, replay_bytes s p q dst tls b r = Some result.
Proof. intros * P B R G. exact (replay_total _ _ _ _ _ _ _ P (pack_words _ B) R G). Qed.

Theorem byte_call_clone : forall s p q dst tls b r,
  placed_arguments s p q dst -> byte_memory b -> data_words r -> word (tls 40) ->
  ((exists c, replay_bytes s p q dst tls b r = Some (ClonePending 46 c)) <-> ~zero_root b p).
Proof.
  intros * P B R G. unfold replay_bytes.
  rewrite (clone_pending_iff _ _ _ _ _ _ _ P (pack_words _ B) R G),(zero_root_exact _ _ B).
  reflexivity.
Qed.

Theorem byte_call_loop : forall s p q dst tls b r,
  placed_arguments s p q dst -> byte_memory b -> data_words r -> word (tls 40) ->
  ((exists u, replay_bytes s p q dst tls b r = Some (TablePending 89 u)) <->
    zero_root b p /\ ~zero_root b q).
Proof.
  intros * P B R G. unfold replay_bytes.
  rewrite (table_pending_iff _ _ _ _ _ _ _ P (pack_words _ B) R G),!(zero_root_exact _ _ B).
  reflexivity.
Qed.

Theorem byte_call_completed : forall s p q dst tls b r,
  placed_arguments s p q dst -> byte_memory b -> data_words r -> word (tls 40) ->
  ((exists e, replay_bytes s p q dst tls b r = Some (CompletedBlock e)) <->
    zero_root b p /\ zero_root b q).
Proof.
  intros * P B R G. unfold replay_bytes.
  rewrite (completed_iff _ _ _ _ _ _ _ P (pack_words _ B) R G),!(zero_root_exact _ _ B).
  reflexivity.
Qed.

Theorem byte_call_source : forall s p q dst tls b r x y refuse,
  placed_arguments s p q dst -> byte_memory b -> data_words r -> word (tls 40) ->
  argument_bytes b p x -> argument_bytes b q y ->
  (exists e, replay_bytes s p q dst tls b r = Some (CompletedBlock e) /\
    replayed_exit s dst (pack b) r (convert (KI 128) (x-y)) (in_kind (KI 128) (x-y)) e) /\
  interpreted_result refuse x y.
Proof.
  intros * P B R G A D. pose proof (pack_words _ B) as M.
  destruct (bytes_read _ _ _ B (placement_left _ _ _ _ P) A) as [X L].
  destruct (bytes_read _ _ _ B (placement_right _ _ _ _ P) D) as [Y H].
  pose proof (placed_constant_method _ _ _ _ _ _ _ refuse P M R G X Y) as [I Src].
  rewrite L,H in I,Src. split;[|exact Src].
  exact (proj1 (replay_invocation_iff _ _ _ _ _ _ _ _ _ P M R G X Y) I).
Qed.
