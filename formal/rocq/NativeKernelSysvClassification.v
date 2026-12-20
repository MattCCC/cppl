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
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque replay_machine replay_dispatch replay_direct dispatch_from.

Theorem clone_pending_iff : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  ((exists c, replay_machine tls (caller_frame s x y dst m r) = Some (ClonePending 46 c)) <->
    m x <> 0).
Proof.
  intros * P M R G. split.
  - intros [c E]. apply pending_clone_exact in E.
    exact (proj1 (proj1 (dispatch_cuts_exact _ _ _ _ _ _ _ _ _ P M R G) E)).
  - intro NZ. exists (helper_frame s x y dst m r (tls 40)).
    apply pending_clone_exact. exact (dispatch_left_cut _ _ _ _ _ _ _ P NZ).
Qed.

Theorem table_pending_iff : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  ((exists u, replay_machine tls (caller_frame s x y dst m r) = Some (TablePending 89 u)) <->
    m x = 0 /\ m y <> 0).
Proof.
  intros * P M R G. pose proof (dispatch_target_test _ _ _ _ _ _ _ 89 P M R G) as H.
  assert (T : 89 = table_target (m y) <-> m y <> 0).
  { rewrite <- table_target_loop. split;apply eq_sym. }
  rewrite T in H. rewrite <- H.
  split;intros [u E];exists u.
  - exact (proj1 (proj1 (pending_table_exact _ _ _ _) E)).
  - apply pending_table_exact. split;[exact E|discriminate].
Qed.

Theorem completed_iff : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  ((exists e, replay_machine tls (caller_frame s x y dst m r) = Some (CompletedBlock e)) <->
    m x = 0 /\ m y = 0).
Proof.
  intros * P M R G. split.
  - intros [e E]. apply replay_exits in E as (u & K & _).
    destruct (proj1 (dispatch_target_test _ _ _ _ _ _ _ 222 P M R G) (ex_intro _ u K)) as [X Y].
    exact (conj X (proj1 (table_target_empty _) (eq_sym Y))).
  - intros [X Y]. destruct (empty_replay _ _ _ _ _ _ _ P M R G X Y) as [e [Run _]].
    exists e. exact Run.
Qed.

Theorem replay_total : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  exists! result, replay_machine tls (caller_frame s x y dst m r) = Some result.
Proof.
  intros * P M R G.
  assert (SomeResult : exists result, replay_machine tls (caller_frame s x y dst m r) = Some result).
  { destruct (Z.eq_dec (m x) 0) as [X|X].
    - destruct (Z.eq_dec (m y) 0) as [Y|Y].
      + destruct (proj2 (completed_iff _ _ _ _ _ _ _ P M R G) (conj X Y)) as [e E].
        exists (CompletedBlock e). exact E.
      + destruct (proj2 (table_pending_iff _ _ _ _ _ _ _ P M R G) (conj X Y)) as [u E].
        exists (TablePending 89 u). exact E.
    - destruct (proj2 (clone_pending_iff _ _ _ _ _ _ _ P M R G) X) as [c E].
      exists (ClonePending 46 c). exact E. }
  destruct SomeResult as [result E]. exists result. split;[exact E|].
  intros other Other. rewrite E in Other. now injection Other.
Qed.
