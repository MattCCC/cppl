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
Import ListNotations.
Local Open Scope Z_scope.

Definition table_loop answer limit fuel m r :=
  match start_cursor m limit r with
  | Some st => run_loop answer limit fuel m st
  | None => None
  end.

Definition seeded_regs (r : bank) := put r 12 (r 4).

Local Opaque start_cursor run_loop.
Theorem cursor_entry : forall m place t (r : bank) limit,
  linked_tree m place 0 t -> t <> Leaf -> r 2 = tree_root place t ->
  (cursor_bound t 3 <= limit)%nat ->
  exists u, start_cursor m limit r = Some (route_entry (tree_order place t) u true) /\
    at_successor u (next_node (tree_order place t) None) /\ stable_base (seeded_regs r) u.
Proof.
  intros * T N Root Bound.
  destruct (start_cursor_ready _ _ _ _ T N r limit Root (Nat.le_trans _ _ _ (first_budget t) Bound))
    as (u & E & Hit & Keep).
  destruct (minimum_first place t N) as (rest & Head).
  exists u. rewrite Head. exact (conj E (conj Hit (kept_base _ _ Keep))).
Qed.

Theorem table_loop_total : forall place t answer m (r : bank) limit,
  framed_replies place t answer -> linked_tree m place 0 t -> data_words m ->
  t <> Leaf -> r 2 = tree_root place t -> (cursor_bound t 3 <= limit)%nat ->
  exists visits exit, table_loop answer limit (length (rows t)) m r = Some (visits,exit).
Proof.
  intros * Fr T M N Root Bound.
  destruct (cursor_entry _ _ _ _ _ T N Root Bound) as (u & E & At & Keep).
  destruct (loop_route _ _ _ _ _ Fr (route_start place _ _ Bound) m u true T M At)
    as (visits & exit & Run & _).
  exists visits,exit. unfold table_loop. rewrite E. rewrite order_rows_length in Run. exact Run.
Qed.

Theorem table_loop_clock : forall place t answer m (r : bank) limit fuel visits exit,
  linked_tree m place 0 t -> t <> Leaf -> r 2 = tree_root place t ->
  (cursor_bound t 3 <= limit)%nat ->
  table_loop answer limit fuel m r = Some (visits,exit) ->
  forall k, table_loop answer limit k m r = Some (visits,exit) <-> (length visits <= k)%nat.
Proof.
  intros * T N Root Bound. destruct (cursor_entry _ _ _ _ _ T N Root Bound) as (u & E & At & Keep).
  unfold table_loop. rewrite E. intro Run. exact (loop_minimum _ _ _ _ _ _ _ (route_boundary _ _ _) Run).
Qed.

Theorem table_loop_post : forall place t answer m (r : bank) limit fuel visits exit,
  framed_replies place t answer -> linked_tree m place 0 t -> data_words m ->
  t <> Leaf -> r 2 = tree_root place t -> (cursor_bound t 3 <= limit)%nat ->
  table_loop answer limit fuel m r = Some (visits,exit) ->
  ordered_prefix visits (tree_order place t) /\ NoDup visits /\
    (reached_constant exit -> visits=tree_order place t) /\
    loop_post place t answer m (seeded_regs r) visits exit.
Proof.
  intros * Fr T M N Root Bound Run.
  destruct (cursor_entry _ _ _ _ _ T N Root Bound) as (u & E & At & Keep).
  unfold table_loop in Run. rewrite E in Run.
  destruct (loop_route_exact _ _ _ _ _ _ _ _ _ _ _ Fr (route_start place _ _ Bound) T M At Run)
    as (Prefix & D & All & Post).
  split;[exact Prefix|]. split;[exact D|]. split;[exact All|].
  destruct exit as [req|pc z|n v].
  - destruct Post as [Missing [Addr Tail]]. destruct Keep as [_ [_ [S _]]].
    exact (conj Missing (conj (eq_trans Addr S) Tail)).
  - exact Post.
  - destruct Post as [W [Frame [Base End]]].
    exact (conj W (conj Frame (conj (stable_base_trans _ _ _ Keep Base) End))).
Qed.
