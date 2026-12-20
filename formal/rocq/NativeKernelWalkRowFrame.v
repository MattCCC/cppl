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
From CppL Require Import NativeKernelWalkCoefficient NativeKernelWalkRowBlock NativeKernelWalkRowExit.
Import ListNotations.
Local Open Scope Z_scope.

Definition node_separate p q := p+64 <= q \/ q+64 <= p.
Definition apart_tree p place t := Forall (node_separate p) (tree_order place t).

Theorem apart_node : forall p place t a, apart_tree p place t ->
  In a (tree_order place t) -> node_separate p a.
Proof.
  intros * T I. exact (proj1 (Forall_forall _ _) T _ I).
Qed.

Theorem row_preserves_node : forall s t p, coefficient_post s t ->
  field_fits (regs s 0) -> node_separate (regs s 0) p ->
  same_node_words (mem s) (mem t) p.
Proof.
  intros * [_ [_ [_ [_ Frame]]]] F Sep i Bound Div.
  destruct (field_offsets _ F) as (L & H & _). apply Frame;
    unfold node_separate in Sep;lia.
Qed.

Theorem row_preserves_tree : forall s e place t,
  data_words (mem s) -> field_fits (regs s 0) -> apart_tree (regs s 0) place t ->
  replay_row s = Some e -> node_frame (mem s) (mem (row_cpu e)) place t.
Proof.
  intros * M F A E p I Ext.
  exact (row_preserves_node _ _ _ (proj2 (row_output _ _ M E)) F (apart_node _ _ _ _ A I)).
Qed.

Theorem row_preserves_links : forall s e place t,
  data_words (mem s) -> field_fits (regs s 0) -> apart_tree (regs s 0) place t ->
  linked_tree (mem s) place 0 t -> replay_row s = Some e ->
  linked_tree (mem (row_cpu e)) place 0 t.
Proof.
  intros * M F A T E. exact (links_frame _ _ _ _ _ T (row_preserves_tree _ _ _ _ M F A E)).
Qed.

Theorem row_preserves_values : forall s e place t,
  data_words (mem s) -> field_fits (regs s 0) -> apart_tree (regs s 0) place t ->
  linked_tree (mem s) place 0 t -> replay_row s = Some e ->
  map (read_wide (mem (row_cpu e))) (tree_order place t) =
  map (read_wide (mem s)) (tree_order place t).
Proof.
  intros * M F A T E.
  exact (framed_coefficients _ _ _ _ _ T (row_preserves_tree _ _ _ _ M F A E)).
Qed.

Theorem row_preserves_source : forall s e,
  data_words (mem s) -> field_fits (regs s 0) -> node_extent (regs s 15) ->
  node_separate (regs s 0) (regs s 15) -> replay_row s = Some e ->
  read_wide (mem (row_cpu e)) (regs s 15) = read_wide (mem s) (regs s 15).
Proof.
  intros * M F Q A E.
  exact (payload_preserved _ _ _ Q (row_preserves_node _ _ _ (proj2 (row_output _ _ M E)) F A)).
Qed.
