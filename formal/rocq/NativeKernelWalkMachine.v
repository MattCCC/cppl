From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeKernelOrderedTable NativeX86Traversal NativeCxxHeap NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeCxxSyntax NativeKernelEncoding NativeKernelCertificate NativeKernelLinearState
  NativeWideSource NativeWideCorrespondence NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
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
From CppL Require Import NativeKernelWalkDecode NativeKernelWalkTargets NativeKernelWalkStep NativeKernelWalkFirst.
From CppL Require Import NativeKernelWalkErase NativeKernelWalkSibling NativeKernelWalkParent NativeKernelWalkClock.
From CppL Require Import NativeKernelWalkLinks NativeKernelWalkKeep NativeKernelWalkMinimum NativeKernelWalkDescent.
From CppL Require Import NativeKernelWalkClimb NativeKernelWalkChain NativeKernelWalkInorder NativeKernelWalkStop.
From CppL Require Import NativeKernelWalkSeek NativeKernelWalkRows NativeKernelWalkScan.
From CppL Require Import NativeKernelWalkDispatch NativeKernelWalkScanExact.
From CppL Require Import NativeKernelWalkFrame NativeKernelWalkDistinct.
From CppL Require Import NativeKernelWalkProjection NativeKernelWalkIndex.
From CppL Require Import NativeKernelWalkCoefficient NativeKernelWalkRowBlock NativeKernelWalkRowExit.
From CppL Require Import NativeKernelWalkRowFrame NativeKernelWalkRowKinds.
From CppL Require Import NativeKernelSysvResultMemory NativeKernelWalkFinalBlock NativeKernelWalkTerminal.
From CppL Require Import NativeKernelWalkContinue NativeKernelWalkTerminalExact NativeKernelWalkRowSource.
From CppL Require Import NativeKernelWalkReplies.
From CppL Require Import NativeKernelWalkCycle NativeKernelWalkReplyFrame.
From CppL Require Import NativeKernelWalkCyclePost.
From CppL Require Import NativeKernelWalkLoop.
From CppL Require Import NativeKernelWalkRoute.
From CppL Require Import NativeKernelWalkLoopClock NativeKernelWalkLoopPost.
From CppL Require Import NativeKernelWalkLoopBound.
From CppL Require Import NativeKernelWalkLoopStart.
From CppL Require Import NativeKernelWalkLoopFinish NativeKernelWalkReplayScan NativeKernelWalkTerminalSource.
From CppL Require Import NativeKernelWalkPrefixState.
Import ListNotations.
Local Open Scope Z_scope.

Inductive traversal_exit :=
| AwaitClone (pc : Z) (c : frame)
| PendingService (req : table_request)
| CoefficientStop (pc : Z) (s : cpu)
| ConstantStop (e : direct_exit).

Definition finish_traversal tls exit :=
  match exit with
  | AwaitTable req => Some (PendingService req)
  | RowErrorEdge pc u => Some (CoefficientStop pc u)
  | AtConstant n u => option_map ConstantStop (replay_direct tls 212 (at_last_block n u))
  end.

Definition resume_table tls answer limit fuel u :=
  match table_loop answer limit fuel (mem u) (regs u) with
  | Some (visits,exit) =>
    match finish_traversal tls exit with
    | Some last => Some (visits,last)
    | None => None
    end
  | None => None
  end.

Definition replay_subtraction tls answer limit fuel entry :=
  match replay_machine tls entry with
  | Some (ClonePending pc c) => Some ([],AwaitClone pc c)
  | Some (TablePending 89 u) => resume_table tls answer limit fuel u
  | Some (CompletedBlock e) => Some ([],ConstantStop e)
  | _ => None
  end.

Local Opaque replay_machine replay_direct table_loop.

Theorem replay_needs_clone : forall tls answer limit fuel entry pc c,
  replay_machine tls entry = Some (ClonePending pc c) ->
  replay_subtraction tls answer limit fuel entry = Some ([],AwaitClone pc c).
Proof. intros * E. unfold replay_subtraction. now rewrite E. Qed.

Theorem replay_direct_exit : forall tls answer limit fuel entry e,
  replay_machine tls entry = Some (CompletedBlock e) ->
  replay_subtraction tls answer limit fuel entry = Some ([],ConstantStop e).
Proof. intros * E. unfold replay_subtraction. now rewrite E. Qed.

Theorem replay_right_loop : forall tls answer limit fuel entry u,
  replay_machine tls entry = Some (TablePending 89 u) ->
  replay_subtraction tls answer limit fuel entry = resume_table tls answer limit fuel u.
Proof. intros * E. unfold replay_subtraction. now rewrite E. Qed.

Theorem resume_table_exact : forall tls answer limit fuel u visits last,
  resume_table tls answer limit fuel u = Some (visits,last) <->
  exists exit, table_loop answer limit fuel (mem u) (regs u) = Some (visits,exit) /\
    finish_traversal tls exit = Some last.
Proof.
  intros. unfold resume_table. split.
  - destruct (table_loop _ _ _ _ _) as [[xs exit]|];[|discriminate].
    destruct (finish_traversal tls exit) as [v|] eqn:E;[|discriminate].
    injection 1 as -> ->. exists exit. exact (conj eq_refl E).
  - intros (exit & E & F). now rewrite E,F.
Qed.

Theorem finish_constant : forall tls exit e,
  finish_traversal tls exit = Some (ConstantStop e) <->
  exists m r, exit = AtConstant m r /\ replay_direct tls 212 (at_last_block m r) = Some e.
Proof.
  intros. split.
  - destruct exit as [req|pc z|n u];[discriminate|discriminate|]. cbn [finish_traversal].
    destruct (replay_direct _ _ _) as [result|] eqn:E;[|discriminate].
    injection 1 as ->. exists n,u. exact (conj eq_refl E).
  - intros (m & r & -> & E). cbn [finish_traversal]. now rewrite E.
Qed.

Theorem finish_waiting : forall tls exit req,
  finish_traversal tls exit = Some (PendingService req) <-> exit = AwaitTable req.
Proof.
  intros. split;[|intros ->;reflexivity]. destruct exit as [p|pc s|m r].
  - injection 1 as ->. reflexivity.
  - discriminate.
  - cbn [finish_traversal]. destruct (replay_direct _ _ _);discriminate.
Qed.

Theorem finish_row_error : forall tls exit pc s,
  finish_traversal tls exit = Some (CoefficientStop pc s) <-> exit = RowErrorEdge pc s.
Proof.
  intros. split;[|intros ->;reflexivity]. destruct exit as [p|ip u|m r].
  - discriminate.
  - injection 1 as -> ->. reflexivity.
  - cbn [finish_traversal]. destruct (replay_direct _ _ _);discriminate.
Qed.
