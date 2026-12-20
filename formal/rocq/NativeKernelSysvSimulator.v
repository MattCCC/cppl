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

(* Both omitted regions retain their actual instruction state, so a
   continuation can start at the target without decoding it again. *)
Inductive replay_result :=
| ClonePending (pc : Z) (c : frame)
| CloneStopped (tr : transfer) (storage_words : bank)
| TablePending (pc : Z) (u : cpu)
| CompletedBlock (e : direct_exit).

Definition continue_stage tls stage :=
  match stage with
  | CloneCut pc c => Some (ClonePending pc c)
  | CloneExit tr w => Some (CloneStopped tr w)
  | TableBranch pc u =>
      if pc =? 222 then option_map CompletedBlock (replay_direct tls pc u)
      else Some (TablePending pc u)
  end.

Definition replay_machine tls entry :=
  match replay_dispatch tls entry with
  | Some stage => continue_stage tls stage
  | None => None
  end.

Local Opaque replay_dispatch replay_direct dispatch_from branch_at call_trace_at.

Theorem pending_clone_exact : forall tls entry pc c,
  replay_machine tls entry = Some (ClonePending pc c) <->
  replay_dispatch tls entry = Some (CloneCut pc c).
Proof.
  intros. unfold replay_machine. destruct (replay_dispatch tls entry) as [[p a|tr w|p u]|];
    cbn [continue_stage];try (split;discriminate).
  - split;injection 1 as -> ->;reflexivity.
  - destruct (p =? 222);[destruct (replay_direct tls p u)|];split;discriminate.
Qed.

Theorem pending_table_exact : forall tls entry pc u,
  replay_machine tls entry = Some (TablePending pc u) <->
  replay_dispatch tls entry = Some (TableBranch pc u) /\ pc <> 222.
Proof.
  intros. unfold replay_machine. split.
  - destruct (replay_dispatch tls entry) as [[p a|tr w|p v]|];cbn [continue_stage];try discriminate.
    destruct (Z.eqb_spec p 222);[destruct (replay_direct tls p v);discriminate|].
    injection 1 as -> ->. auto.
  - intros [E H]. rewrite E. unfold continue_stage. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity.
Qed.

Theorem replay_exits : forall tls entry e,
  replay_machine tls entry = Some (CompletedBlock e) <->
  exists u, replay_dispatch tls entry = Some (TableBranch 222 u) /\
    replay_direct tls 222 u = Some e.
Proof.
  intros. unfold replay_machine. split.
  - destruct (replay_dispatch tls entry) as [[p a|tr w|p v]|];cbn [continue_stage];try discriminate.
    destruct (Z.eqb_spec p 222) as [->|];[|discriminate].
    destruct (replay_direct tls 222 v) as [a|] eqn:E;[|discriminate]. injection 1 as ->.
    exists v. exact (conj eq_refl E).
  - intros (u & E & D). rewrite E. change (option_map CompletedBlock (replay_direct tls 222 u) = Some (CompletedBlock e)).
    now rewrite D.
Qed.

Theorem replay_from_trace : forall s x y dst tls m r e,
  replay_machine tls (caller_frame s x y dst m r) = Some (CompletedBlock e) <->
  exists u, dispatch_from s x y dst tls m r u 222 /\ replay_direct tls 222 u = Some e.
Proof.
  intros. rewrite replay_exits. split;intros (u & D & E);exists u;split;try exact E.
  - apply replay_dispatch_exact. exact D.
  - apply replay_dispatch_exact. exact D.
Qed.

Theorem replay_observed : forall s x y dst tls m r e,
  replay_machine tls (caller_frame s x y dst m r) = Some (CompletedBlock e) ->
  machine_stop s x y dst tls m r (as_stop e).
Proof.
  intros * Run. apply replay_from_trace in Run as (u & (t & w & E & B) & D).
  exists t,w. exact (conj E (exit_reaches_stop _ _ _ _ _ B D)).
Qed.
