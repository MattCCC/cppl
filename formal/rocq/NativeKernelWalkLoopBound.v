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
Import ListNotations.
Local Open Scope Z_scope.

Definition route_entry xs r flag := AtInstruction (destination_pc (next_node xs None)) r flag.

Local Opaque run_loop run_cycle next_cursor.
Theorem loop_route : forall place t limit answer xs,
  framed_replies place t answer -> valid_route place t limit xs ->
  forall m r flag, linked_tree m place 0 t -> data_words m ->
  at_successor r (next_node xs None) ->
  exists visits exit, run_loop answer limit (length xs) m (route_entry xs r flag) = Some (visits,exit) /\
    ordered_prefix visits xs /\ (reached_constant exit -> visits=xs) /\
    loop_post place t answer m r visits exit.
Proof.
  intros place t limit answer xs Fr. induction xs as [|p tail IH];
    intros Route m r flag T M At.
  - exists [],(AtConstant m r). split;[apply loop_constant|].
    split;[apply prefix_refl|]. split;[reflexivity|].
    split;[exact M|]. split;[intros a I E i Pos Al;reflexivity|].
    split;[repeat split|exact At].
  - change (r 15 = p) in At. subst p.
    change (route_entry (r 15::tail) r flag) with (AtInstruction 104 r flag).
    destruct (cycle_progress _ _ _ _ r Fr T) as (out & E & Data).
    destruct out as [req|pc z|n next].
    + exists [r 15],(AwaitTable req). split;[apply loop_wait;exact E|].
      split;[apply prefix_one|]. split;[intros []|exact (loop_post_wait _ _ _ _ _ _ Fr T E)].
    + exists [r 15],(RowErrorEdge pc z). split;[apply loop_error;exact E|].
      split;[apply prefix_one|]. split;[intros []|exact (loop_post_error _ _ _ _ _ _ _ Fr T E)].
    + destruct Data as [W [Stable Frame]].
      destruct (route_step _ _ _ _ _ _ _ _ _ _ T Fr Route eq_refl E)
        as (u & g & Next & Hit & Base).
      pose proof (links_frame _ _ _ _ _ T Frame) as Links.
      destruct (IH (route_tail _ _ _ _ _ Route) n u g Links W Hit)
        as (seen & exit & Run & Prefix & End & Post).
      exists (r 15::seen),exit. split.
      * exact (loop_cons _ _ _ _ _ flag _ _ _ _ _ E Next Run).
      * split;[exact (prefix_prepend _ _ _ Prefix)|].
        split;[intro Done;now rewrite (End Done)|].
        exact (loop_post_lift _ _ _ _ _ _ _ _ _ Frame Base Post).
Qed.

Theorem route_boundary : forall xs r flag, at_boundary (route_entry xs r flag) = true.
Proof. intros. apply exit_is_boundary. Qed.

Theorem loop_route_exact : forall place t limit answer xs m r flag fuel visits exit,
  framed_replies place t answer -> valid_route place t limit xs ->
  linked_tree m place 0 t -> data_words m -> at_successor r (next_node xs None) ->
  run_loop answer limit fuel m (route_entry xs r flag) = Some (visits,exit) ->
  ordered_prefix visits xs /\ NoDup visits /\ (reached_constant exit -> visits=xs) /\
  loop_post place t answer m r visits exit.
Proof.
  intros * Fr Route T M At E.
  destruct (loop_route _ _ _ _ _ Fr Route m r flag T M At) as (ys & last & H & Prefix & Post).
  destruct (loop_results_unique _ _ _ _ _ _ _ _ _ _ (route_boundary _ _ _) E H) as [-> ->].
  exact (conj Prefix (conj (prefix_distinct _ _ Prefix (route_nodup _ _ _ _ _ T Route)) Post)).
Qed.
