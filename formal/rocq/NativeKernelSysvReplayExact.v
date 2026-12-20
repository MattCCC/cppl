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
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque replay_machine.

Theorem exit_observation : forall s dst m r z ok e,
  replayed_exit s dst m r z ok e -> stop_observation s dst (as_stop e) z ok.
Proof.
  intros * H. destruct e as [pc v|pc out [guard|ip final]].
  - exact H.
  - contradiction.
  - destruct H as (P & T & Data & _). exact (conj P (conj T Data)).
Qed.

Theorem exit_determined : forall s x y dst tls m r e,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 ->
  replay_machine tls (caller_frame s x y dst m r) = Some (CompletedBlock e) ->
  let d := field_difference m x y in
  replayed_exit s dst m r (convert (KI 128) d) (in_kind (KI 128) d) e.
Proof.
  intros * P M R G X Y Run.
  destruct (empty_replay _ _ _ _ _ _ _ P M R G X Y) as [f [Hit K]].
  rewrite Run in Hit. injection Hit as <-. exact K.
Qed.

Theorem replay_invocation_iff : forall s x y dst tls m r z ok,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 ->
  (invocation_at s x y dst tls m r z ok <->
    exists e, replay_machine tls (caller_frame s x y dst m r) = Some (CompletedBlock e) /\
      replayed_exit s dst m r z ok e).
Proof.
  intros * P M R G X Y. split.
  - intro I. exact (invocation_replayed _ _ _ _ _ _ _ _ _ I
      (proj2 (to_direct_iff _ _ _ _ _ _ _ P M R G X) Y)).
  - intros (e & Run & Match). apply (proj2 (invocation_exact _ _ _ _ _ _ _ P M R G X Y z ok)).
    pose proof (exit_determined _ _ _ _ _ _ _ _ P M R G X Y Run) as K.
    exact (stop_unique_value _ _ _ _ _ _ _ (exit_observation _ _ _ _ _ _ _ Match)
      (exit_observation _ _ _ _ _ _ _ K)).
Qed.

Theorem replay_stop_iff : forall s x y dst tls m r stop,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 ->
  (machine_stop s x y dst tls m r stop <->
    exists e, replay_machine tls (caller_frame s x y dst m r) = Some (CompletedBlock e) /\
      as_stop e = stop).
Proof.
  intros * P M R G X Y. split.
  - intro H. destruct (empty_replay _ _ _ _ _ _ _ P M R G X Y) as [e [Run _]].
    exists e. exact (conj Run (unique_machine_stop _ _ _ _ _ _ _ _ _
      (replay_observed _ _ _ _ _ _ _ _ Run) H)).
  - intros (e & Run & <-). exact (replay_observed _ _ _ _ _ _ _ _ Run).
Qed.
