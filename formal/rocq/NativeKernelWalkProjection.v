From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeKernelOrderedTable NativeX86Traversal NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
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
From CppL Require Import NativeKernelWalkDecode NativeKernelWalkTargets NativeKernelWalkStep NativeKernelWalkFirst.
From CppL Require Import NativeKernelWalkErase NativeKernelWalkSibling NativeKernelWalkParent NativeKernelWalkClock.
From CppL Require Import NativeKernelWalkLinks NativeKernelWalkKeep NativeKernelWalkMinimum NativeKernelWalkDescent.
From CppL Require Import NativeKernelWalkClimb NativeKernelWalkChain NativeKernelWalkInorder NativeKernelWalkStop.
From CppL Require Import NativeKernelWalkSeek NativeKernelWalkRows NativeKernelWalkScan.
From CppL Require Import NativeKernelWalkDispatch NativeKernelWalkScanExact.
From CppL Require Import NativeKernelWalkFrame NativeKernelWalkDistinct.
Import ListNotations.
Local Open Scope Z_scope.

(* A read-only projection of the right-hand traversal at the actual
   exit from the copy block. There are no calls on the direct path. *)
Definition replay_cursor tls entry limit fuel :=
  match replay_machine tls entry with
  | Some (TablePending 89 u) => scan_table (mem u) limit fuel (regs u)
  | Some (CompletedBlock _) => Some []
  | _ => None
  end.

Local Opaque replay_machine replay_dispatch scan_table.

Theorem dispatch_loop_state : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y <> 0 ->
  exists u, replay_machine tls (caller_frame s x y dst m r) = Some (TablePending 89 u) /\
    dispatch_from s x y dst tls m r u 89 /\ dispatch_values s x y dst m r u.
Proof.
  intros * P M R G X Y. destruct (dispatch_table _ _ _ _ _ _ _ P M R G X) as (u & E & Data).
  rewrite (proj2 (table_target_loop _) Y) in E. exists u. split.
  - apply pending_table_exact. split;[exact E|lia].
  - exact (conj (proj1 (replay_dispatch_exact _ _ _ _ _ _ _ _ _) E) Data).
Qed.

Theorem dispatch_loop_tree : forall s x y dst tls m r place t,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = tree_root place t -> linked_tree m place 0 t -> clear_tree s place t ->
  t <> Leaf ->
  exists u, replay_machine tls (caller_frame s x y dst m r) = Some (TablePending 89 u) /\
    regs u 2 = tree_root place t /\ linked_tree (mem u) place 0 t /\
    node_frame m (mem u) place t /\ ready_at s x y dst r (regs u).
Proof.
  intros * P M R G X Root T A N.
  assert (NZ : m y <> 0) by (rewrite Root;exact (proj2 (linked_nonzero _ _ _ _ T) N)).
  destruct (dispatch_loop_state _ _ _ _ _ _ _ P M R G X NZ) as (u & Run & D & Ready & E & _).
  pose proof (dispatch_tree_frame _ _ _ _ _ _ _ _ _ _ _ P M R G X D A) as F.
  exists u. exact (conj Run (conj (eq_trans E Root) (conj (links_frame _ _ _ _ _ T F)
    (conj F Ready)))).
Qed.

Theorem replay_cursor_exact : forall s x y dst tls m r place t limit fuel,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = tree_root place t -> linked_tree m place 0 t -> clear_tree s place t ->
  (cursor_bound t 3 <= limit)%nat ->
  replay_cursor tls (caller_frame s x y dst m r) limit fuel =
    if Nat.leb (length (rows t)) fuel then Some (tree_order place t) else None.
Proof.
  intros * P M R G X Root T A Limit. unfold replay_cursor.
  destruct (Z.eq_dec (m y) 0) as [Y|Y].
  - assert (Empty : t = Leaf).
    { destruct t;[reflexivity|]. exfalso. apply (proj2 (linked_nonzero _ _ _ _ T));[discriminate|].
      exact (eq_trans (eq_sym Root) Y). }
    destruct (empty_replay _ _ _ _ _ _ _ P M R G X Y) as [e [Run _]].
    rewrite Run,Empty. reflexivity.
  - assert (N : t <> Leaf) by (intros ->;exact (Y Root)).
    destruct (dispatch_loop_tree _ _ _ _ _ _ _ _ _ P M R G X Root T A N)
      as (u & Run & E & Links & _).
    rewrite Run. exact (scan_exact _ _ _ Links _ _ _ E Limit).
Qed.
