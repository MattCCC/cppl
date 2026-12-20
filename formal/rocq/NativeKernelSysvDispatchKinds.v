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
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque start_clone dispatch_from clone_return branch_at call_trace_at.

Theorem dispatch_left_cut : forall s x y dst tls m r,
  placed_arguments s x y dst -> m x <> 0 ->
  replay_dispatch tls (caller_frame s x y dst m r) =
    Some (CloneCut 46 (helper_frame s x y dst m r (tls 40))).
Proof.
  intros * P NZ. unfold replay_dispatch. rewrite (replay_clone_entry _ _ _ _ _ _ _ P).
  rewrite (proj2 (Z.eqb_neq _ _) NZ). reflexivity.
Qed.

Theorem dispatch_table : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 ->
  exists u, replay_dispatch tls (caller_frame s x y dst m r) =
    Some (TableBranch (table_target (m y)) u) /\ dispatch_values s x y dst m r u.
Proof.
  intros * P M R G X.
  destruct (placed_dispatch _ _ _ _ _ _ _ P M R G X) as (u & Trace & Values).
  exists u. split;[apply replay_dispatch_exact;exact Trace|exact Values].
Qed.

Local Opaque replay_dispatch.

Theorem dispatch_cannot_fail : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  replay_dispatch tls (caller_frame s x y dst m r) <> None.
Proof.
  intros * P M R G. destruct (Z.eq_dec (m x) 0) as [X|X].
  - destruct (dispatch_table _ _ _ _ _ _ _ P M R G X) as [u [E _]]. rewrite E. discriminate.
  - rewrite (dispatch_left_cut _ _ _ _ _ _ _ P X). discriminate.
Qed.

Theorem dispatch_target_test : forall s x y dst tls m r ip,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  ((exists u, replay_dispatch tls (caller_frame s x y dst m r) =
    Some (TableBranch ip u)) <-> m x = 0 /\ ip = table_target (m y)).
Proof.
  intros * P M R G. split.
  - intros [u Hit]. destruct (Z.eq_dec (m x) 0) as [X|X].
    + split;[exact X|]. apply (proj1 (dispatch_exact _ _ _ _ _ _ _ P M R G X ip)).
      exists u. apply replay_dispatch_exact. exact Hit.
    + rewrite (dispatch_left_cut _ _ _ _ _ _ _ P X) in Hit. discriminate.
  - intros [X ->]. destruct (dispatch_table _ _ _ _ _ _ _ P M R G X) as [u [E _]].
    exists u. exact E.
Qed.

Theorem dispatch_cuts_exact : forall s x y dst tls m r pc c,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  (replay_dispatch tls (caller_frame s x y dst m r) = Some (CloneCut pc c) <->
    m x <> 0 /\ pc = 46 /\ c = helper_frame s x y dst m r (tls 40)).
Proof.
  intros * P M R G. destruct (Z.eq_dec (m x) 0) as [X|X].
  - destruct (dispatch_table _ _ _ _ _ _ _ P M R G X) as [u [E _]].
    rewrite E. split;[discriminate|tauto].
  - rewrite (dispatch_left_cut _ _ _ _ _ _ _ P X). split.
    + injection 1 as <- <-. auto.
    + intros [_ [-> ->]]. reflexivity.
Qed.
