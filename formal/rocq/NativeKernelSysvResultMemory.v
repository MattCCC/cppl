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

Theorem byte_flag_write : forall m a, byte_memory (put (view m) a 1).
Proof.
  unfold byte_memory,put. intros m a i. destruct (i =? a).
  - unfold byte_value. lia.
  - exact (viewed_bytes m i).
Qed.

Theorem stored_byte_memory : forall t out pc,
  store_at 388 t = Some (out,pc) -> byte_memory out.
Proof.
  intros. destruct code_targets as (_ & _ & _ & _ & R).
  unfold store_at in H. rewrite R in H. unfold run_stores in H.
  rewrite result_decode in H. injection H as <- _. apply byte_flag_write.
Qed.

Theorem invocation_memory : forall s p q dst tls m r z ok,
  invocation_at s p q dst tls m r z ok ->
  exists event, machine_stop s p q dst tls m r event /\ byte_memory (last_bytes event).
Proof.
  intros * (t & w & Start & Path). destruct ok.
  - destruct Path as (u & v & out & saved & final & T & F & A & _).
    exists (ResultStored 407 out). split.
    + exists t,w. exact (conj Start A).
    + exact (stored_byte_memory _ _ _ (empty_store_target _ _ _ _ _ T F A)).
  - destruct Path as (v & A & _). exists (OverflowEdge 246 v). split.
    + exists t,w. exact (conj Start A).
    + apply viewed_bytes.
Qed.

Theorem stop_memory : forall s p q dst tls m r event,
  placed_arguments s p q dst -> data_words m -> data_words r -> word (tls 40) ->
  m p = 0 -> m q = 0 -> machine_stop s p q dst tls m r event ->
  byte_memory (last_bytes event).
Proof.
  intros * P M R G X Y Stop.
  destruct (invocation_memory _ _ _ _ _ _ _ _ _
    (proj1 (placed_invocation _ _ _ _ _ _ _ plain_platform P M R G X Y))) as (f & F & Valid).
  rewrite (unique_machine_stop _ _ _ _ _ _ _ _ _ Stop F). exact Valid.
Qed.

Local Opaque replay_machine.

Theorem byte_replay_memory : forall s p q dst tls b r e,
  placed_arguments s p q dst -> byte_memory b -> data_words r -> word (tls 40) ->
  replay_bytes s p q dst tls b r = Some (CompletedBlock e) ->
  byte_memory (last_bytes (as_stop e)).
Proof.
  intros * P B R G E. unfold replay_bytes in E.
  destruct (proj1 (completed_iff _ _ _ _ _ _ _ P (pack_words _ B) R G)
    (ex_intro _ e E)) as [X Y].
  exact (stop_memory s p q dst tls (pack b) r (as_stop e) P (pack_words _ B) R G X Y
    (replay_observed s p q dst tls (pack b) r e E)).
Qed.
