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
Import ListNotations.
Local Open Scope Z_scope.

(* Outside the two active frames, each aligned source word survives
   the empty clone, the return and the builder copy prefix. *)
Theorem dispatch_external : forall s x y dst tls m r u pc,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> dispatch_from s x y dst tls m r u pc ->
  forall p width i, outside_frames s p width -> 0 <= i < width -> (8 | p+i) ->
  mem u (p+i) = m (p+i).
Proof.
  intros * P M R G X (t & w & Start & Step) p width i Away Pos Align.
  destruct (trace_initial _ _ _ _ _ _ _ _ _ P X Start) as [-> (_ & S & Q & _)].
  pose proof (saved_machine_words _ _ _ _ _ _ _ P M R G) as W.
  destruct P as [Room Left Right Target AX AY AD].
  assert (Fit : field_fits (t 4)) by (rewrite S;now apply frames_hold_constant).
  assert (Rhs : field_fits (t 14)) by now rewrite Q.
  assert (Apart : separated (t 4) (t 14)) by (rewrite S,Q;now apply frames_away_from_rhs).
  assert (No : forall j, 0 <= j <= 24 -> p+i <> offset (t 4) j).
  { intros * J. unfold offset. rewrite S,Z.mod_small.
    - unfold outside_frames in Away. lia.
    - unfold room_for_frames in Room. lia. }
  rewrite (dispatch_frame _ _ _ _ _ _ Fit Rhs Apart Step _ (No 16 ltac:(lia)) (No 24 ltac:(lia))).
  rewrite (pack_view _ _ W Align).
  exact (empty_save_away _ _ _ _ _ _ _ _ _ Away _ Pos).
Qed.

Definition same_node_words (m n : bank) p :=
  forall i, 0 <= i < 64 -> (8 | i) -> n (p+i) = m (p+i).

Theorem dispatch_node : forall s x y dst tls m r u pc,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> dispatch_from s x y dst tls m r u pc ->
  forall p, node_extent p -> outside_frames s p 64 -> same_node_words m (mem u) p.
Proof.
  intros * P M R G X D p [_ [_ [j Eq]]] Away i Pos [k I].
  apply (dispatch_external _ _ _ _ _ _ _ _ _ P M R G X D _ _ _ Away Pos).
  exists (2*j+k). lia.
Qed.

Theorem links_preserved : forall m n p, node_extent p -> same_node_words m n p ->
  node_left n p = node_left m p /\ node_right n p = node_right m p /\
  node_parent n p = node_parent m p.
Proof.
  intros * E Same. destruct (linked_offsets _ E) as (L & R & P & _).
  unfold node_left,node_right,node_parent. rewrite L,R,P.
  split;[apply Same;[lia|exists 4;lia]|]. split;apply Same;try lia.
  - exists 5. lia.
  - exists 6. lia.
Qed.

Theorem payload_preserved : forall m n p, node_extent p -> same_node_words m n p ->
  read_wide n p = read_wide m p.
Proof.
  intros * [Pos [Bound A]] Same.
  assert (F : field_fits p) by (unfold field_fits;split;[lia|split;[lia|exact A]]).
  unfold read_wide,low,high. destruct (field_offsets p F) as (L & R & _).
  rewrite L,R. f_equal.
  - apply Same;[lia|exists 2;lia].
  - apply Same;[lia|exists 3;lia].
Qed.
