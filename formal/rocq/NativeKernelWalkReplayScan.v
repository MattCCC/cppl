From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeKernelOrderedTable NativeX86Traversal NativeCxxHeap NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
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
From CppL Require Import NativeKernelWalkProjection NativeKernelWalkIndex.
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque replay_machine.

Section RightInput.
  Variables s x y dst : Z.
  Variables tls m r : bank.
  Variable place : nat -> Z.
  Variable t : tree.
  Hypothesis Place : placed_arguments s x y dst.
  Hypothesis Words : data_words m.
  Hypothesis Regs : data_words r.
  Hypothesis Guard : word (tls 40).
  Hypothesis Empty : m x = 0.
  Hypothesis Root : m y = tree_root place t.
  Hypothesis Links : linked_tree m place 0 t.
  Hypothesis Outside : clear_tree s place t.

  Theorem replay_cursor_all :
    replay_cursor tls (caller_frame s x y dst m r) (cursor_bound t 3) (length (rows t)) =
      Some (tree_order place t).
  Proof.
    rewrite (replay_cursor_exact _ _ _ _ _ _ _ _ _ _ _ Place Words Regs Guard Empty Root
      Links Outside (Nat.le_refl _)),Nat.leb_refl. reflexivity.
  Qed.

  Theorem replay_cursor_rows : forall limit fuel xs, (cursor_bound t 3 <= limit)%nat ->
    replay_cursor tls (caller_frame s x y dst m r) limit fuel = Some xs ->
    xs = tree_order place t /\ length xs = length (rows t) /\ NoDup xs.
  Proof.
    intros * Bound. rewrite (replay_cursor_exact _ _ _ _ _ _ _ _ _ _ _ Place Words Regs
      Guard Empty Root Links Outside Bound).
    destruct (Nat.leb _ _);[|discriminate]. injection 1 as <-.
    exact (conj eq_refl (conj (order_rows_length _ _) (linked_distinct _ _ _ Links))).
  Qed.

  Theorem replay_cursor_source : forall M i row limit fuel xs,
    nodes_in M None t -> nth_error (rows t) i = Some row -> (cursor_bound t 3 <= limit)%nat ->
    replay_cursor tls (caller_frame s x y dst m r) limit fuel = Some xs ->
    exists a, nth_error xs i = Some (place a) /\ nth_error (cells t) i = Some a /\
      fetch M (member (at_cell a) s_row) = Some (VPair (fst row) (snd row)).
  Proof.
    intros * Source Row Bound Run. destruct (replay_cursor_rows _ _ _ Bound Run) as [-> _].
    destruct (indexed_row _ _ _ _ _ _ Links Source Row) as (a & A & F & _).
    exists a. exact (conj (order_index _ _ _ _ A) (conj A F)).
  Qed.

  Theorem replay_first_insert : t <> Leaf ->
    exists u args, replay_machine tls (caller_frame s x y dst m r) = Some (TablePending 89 u) /\
      ticks (mem u) (5 * left_height t + 4) (AtInstruction 89 (regs u) false) =
        Some (BeforeCall InsertSymbol 117 args) /\
      args 7 = s /\ args 6 = 0 /\ args 2 = minimum_node place t /\ args 15 = minimum_node place t.
  Proof.
    intro N. destruct (dispatch_loop_tree _ _ _ _ _ _ _ _ _ Place Words Regs Guard Empty
      Root Links Outside N) as (u & E & Y & T & F & Ready).
    destruct (insert_minimum _ _ _ _ T N _ false Y) as (args & Hit & D & Rest).
    exists u,args. exact (conj E (conj Hit (conj (eq_trans D (proj1 (proj2 Ready))) Rest))).
  Qed.

  Theorem replay_preserves_right : t <> Leaf ->
    exists u, replay_machine tls (caller_frame s x y dst m r) = Some (TablePending 89 u) /\
      map (read_wide (mem u)) (tree_order place t) = map (read_wide m) (tree_order place t) /\
      linked_tree (mem u) place 0 t.
  Proof.
    intro N. destruct (dispatch_loop_tree _ _ _ _ _ _ _ _ _ Place Words Regs Guard Empty
      Root Links Outside N) as (u & E & Y & T & F & Ready).
    exists u. exact (conj E (conj (framed_coefficients _ _ _ _ _ Links F) T)).
  Qed.
End RightInput.
