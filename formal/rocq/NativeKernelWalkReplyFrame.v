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
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque replay_row.

Theorem updated_tree : forall s place t e, continuable s place t -> replay_row s = Some e ->
  data_words (mem (row_cpu e)) /\ linked_tree (mem (row_cpu e)) place 0 t /\
  node_frame (mem s) (mem (row_cpu e)) place t.
Proof.
  intros * [M [P [Apart T]]] E.
  pose proof (row_preserves_tree _ _ _ _ M P Apart E) as F.
  destruct (row_output _ _ M E) as [_ [_ [_ [_ [W _]]]]].
  exact (conj W (conj (links_frame _ _ _ _ _ T F) F)).
Qed.

Theorem row_exit_addresses : forall s e, data_words (mem s) -> replay_row s = Some e ->
  match e with
  | RowOverflow pc _ => pc = 442
  | RowAdvance pc _ _ | RowRemove pc _ _ => pc = 163
  end.
Proof.
  intros * M Run. rewrite (proj1 (row_output _ _ M Run)). unfold expected_row.
  destruct (in_kind _ _),(coefficient_delta s =? 0);reflexivity.
Qed.

Theorem row_call_keeps : forall s pc args u, data_words (mem s) ->
  replay_row s = Some (RowRemove pc args u) -> stable_return (regs s) args.
Proof.
  intros * M Run. destruct (row_output _ _ M Run) as [E [Ready _]].
  cbn [row_cpu] in E,Ready. unfold expected_row in E.
  destruct (in_kind _ _),(coefficient_delta s =? 0);try discriminate E.
  injection E as -> ->. destruct (live_after_coefficient _ _ Ready) as [_ [F K]].
  exact (stable_return_trans _ _ _ (conj (kept_base _ _ K) F) (remove_keeps _)).
Qed.

Theorem row_move_keeps : forall s pc r u, data_words (mem s) ->
  replay_row s = Some (RowAdvance pc r u) -> stable_return (regs s) r.
Proof.
  intros * M Run. destruct (row_advance_registers _ _ _ _ M Run) as (_ & Y & K & _).
  exact (conj (kept_base _ _ K) Y).
Qed.

Theorem insert_remove_keeps : forall place t answer m r s args u after,
  framed_replies place t answer -> linked_tree m place 0 t ->
  answer (insert_request m r) = Some s -> replay_row s = Some (RowRemove 163 args u) ->
  answer (erase_request u args) = Some after ->
  data_words (mem after) /\ stable_return r (regs after) /\ node_frame m (mem after) place t.
Proof.
  intros * Fr T I E R.
  destruct (service_insert _ _ _ _ _ _ Fr T I) as (Pre & K & A).
  destruct (updated_tree _ _ _ _ Pre E) as (W & Links & B).
  destruct (service_remove place t answer u args after Fr Links R) as (M & L & Keep & C).
  pose proof (stable_return_trans _ _ _ K (row_call_keeps _ _ _ _ (proj1 Pre) E)) as S.
  exact (conj M (conj (stable_return_trans _ _ _ S Keep)
    (node_frame_trans _ _ _ _ _ (node_frame_trans _ _ _ _ _ A B) C))).
Qed.

Theorem insert_move_keeps : forall place t answer m r s next u,
  framed_replies place t answer -> linked_tree m place 0 t ->
  answer (insert_request m r) = Some s -> replay_row s = Some (RowAdvance 163 next u) ->
  data_words (mem u) /\ stable_return r next /\ node_frame m (mem u) place t.
Proof.
  intros * Fr T I E.
  destruct (service_insert _ _ _ _ _ _ Fr T I) as (Pre & K & A).
  destruct (updated_tree _ _ _ _ Pre E) as (W & Links & B).
  exact (conj W (conj (stable_return_trans _ _ _ K (row_move_keeps _ _ _ _ (proj1 Pre) E))
    (node_frame_trans _ _ _ _ _ A B))).
Qed.
