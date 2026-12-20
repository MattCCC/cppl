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
Import ListNotations.
Local Open Scope Z_scope.

Definition prefix_layout m r := last_layout (Cpu (seeded_regs r) m false false).
Definition at_last_block m r := Cpu r m false false.

Local Opaque table_loop replay_direct.

Section Completed.
  Variables place : nat -> Z.
  Variable t : tree.
  Variable answer : replies.
  Variables m r : bank.
  Variables limit fuel : nat.
  Variable visits : list Z.
  Variables n u : bank.
  Hypothesis Service : framed_replies place t answer.
  Hypothesis Tree : linked_tree m place 0 t.
  Hypothesis Layout : prefix_layout m r.
  Hypothesis Nonempty : t <> Leaf.
  Hypothesis Root : r 2 = tree_root place t.
  Hypothesis Bound : (cursor_bound t 3 <= limit)%nat.
  Hypothesis Done : table_loop answer limit fuel m r = Some (visits,AtConstant n u).

  Theorem loop_done : visits = tree_order place t /\
    node_frame m n place t /\ last_layout (at_last_block n u) /\
    stable_base (seeded_regs r) u /\ u 15 = 0.
  Proof.
    destruct (table_loop_post _ _ _ _ _ _ _ _ _ Service Tree (proj1 Layout)
      Nonempty Root Bound Done) as (_ & _ & All & M & Frame & K & End).
    exact (conj (All I) (conj Frame (conj (base_layout _ _ _ _ K M Layout) (conj K End)))).
  Qed.

  Theorem loop_done_addresses : length visits = length (rows t) /\ NoDup visits.
  Proof.
    rewrite (proj1 loop_done). exact (conj (order_rows_length _ _) (linked_distinct _ _ _ Tree)).
  Qed.

  Theorem loop_done_input : linked_tree n place 0 t /\
    map (read_wide n) visits = map (read_wide m) visits.
  Proof.
    destruct loop_done as [-> [Frame _]]. exact (conj (links_frame _ _ _ _ _ Tree Frame)
      (framed_coefficients _ _ _ _ _ Tree Frame)).
  Qed.

  Theorem loop_done_fuel : forall k,
    table_loop answer limit k m r = Some (visits,AtConstant n u) <-> (length (rows t) <= k)%nat.
  Proof.
    intro k. rewrite (table_loop_clock _ _ _ _ _ _ _ _ _ Tree Nonempty Root Bound Done),
      (proj1 loop_done_addresses). reflexivity.
  Qed.

  Theorem loop_done_machine : forall tls, exists e,
    replay_direct tls 212 (at_last_block n u) = Some e /\ last_exit tls (at_last_block n u) e.
  Proof. intro tls. exact (last_exit_total tls _ (proj1 (proj2 (proj2 loop_done)))). Qed.

  Theorem loop_done_stack : u 3 = r 3 /\ u 4 = r 4 /\ u 12 = r 4 /\ u 14 = r 14.
  Proof. exact (proj1 (proj2 (proj2 (proj2 loop_done)))). Qed.

  Theorem loop_done_difference : last_delta (at_last_block n u) = read_wide n (r 4) - read_wide n (r 14).
  Proof.
    destruct loop_done_stack as (_ & SP & _ & RHS).
    unfold last_delta,at_last_block. cbn [regs mem]. now rewrite SP,RHS.
  Qed.
End Completed.
