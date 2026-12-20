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
Import ListNotations.
Local Open Scope Z_scope.

(* Responses may modify the result tree. The right tree retains
   the same sequence of addresses across changes to its backing bank. *)
Definition valid_route place t limit xs :=
  forall m, linked_tree m place 0 t -> successive m limit xs None.

Theorem route_start : forall place t limit, (cursor_bound t 3 <= limit)%nat ->
  valid_route place t limit (tree_order place t).
Proof.
  intros * Bound m T. exact (successive_more _ _ _ _ _ (ordered_traversal _ _ _ T) Bound).
Qed.

Theorem route_tail : forall place t limit p xs, valid_route place t limit (p::xs) ->
  valid_route place t limit xs.
Proof. intros * Chain m T. exact (proj2 (Chain m T)). Qed.

Theorem route_suffix : forall place t limit xs ys, valid_route place t limit (xs++ys) ->
  valid_route place t limit ys.
Proof.
  intros * Chain m T. exact (proj2 (proj1 (successive_append _ _ _ _ _) (Chain m T))).
Qed.

Theorem route_nodup : forall place t m limit xs, linked_tree m place 0 t ->
  valid_route place t limit xs -> NoDup xs.
Proof. intros * T Chain. exact (successive_distinct _ _ _ (Chain m T)). Qed.

Definition resumed_cursor n limit next after r :=
  exists u flag, next_cursor n limit next = Some (AtInstruction (destination_pc after) u flag) /\
    at_successor u after /\ stable_base r u.

Theorem route_step : forall place t m answer limit p xs (r : bank) n next,
  linked_tree m place 0 t -> framed_replies place t answer ->
  valid_route place t limit (p::xs) -> r 15 = p ->
  run_cycle answer m r = Some (AdvanceFrom n next) ->
  resumed_cursor n limit next (next_node xs None) r.
Proof.
  intros * T Fr Route Here E. destruct (cycle_frame _ _ _ _ _ _ _ Fr T E) as [N [_ [[K H] _]]].
  pose proof (proj1 (Route n N)) as Follow.
  destruct (next_cursor_ready _ _ _ _ Follow next (eq_trans H Here)) as (u & g & Step & End & Keep).
  exists u,g. exact (conj Step (conj End (stable_base_trans _ _ _ K (kept_base _ _ Keep)))).
Qed.

Theorem base_layout : forall m n r u, stable_base r u -> data_words n ->
  last_layout (Cpu r m false false) -> last_layout (Cpu u n false false).
Proof.
  intros * [D [SP _]] W L. unfold last_layout in *. cbn [regs mem] in *.
  rewrite D,SP. exact (conj W (proj2 L)).
Qed.

Theorem route_continues : forall place t m answer limit p xs (r : bank) n next,
  linked_tree m place 0 t -> framed_replies place t answer ->
  valid_route place t limit (p::xs) -> r 15 = p ->
  run_cycle answer m r = Some (AdvanceFrom n next) ->
  last_layout (Cpu r m false false) ->
  let after := next_node xs None in
  exists u flag, next_cursor n limit next = Some (AtInstruction (destination_pc after) u flag) /\
    at_successor u after /\ stable_base r u /\ last_layout (Cpu u n false false).
Proof.
  intros * T Fr Route Here E L.
  destruct (route_step _ _ _ _ _ _ _ _ _ _ T Fr Route Here E) as (u & flag & H & A & K).
  destruct (cycle_frame _ _ _ _ _ _ _ Fr T E) as (_ & W & _).
  exists u,flag. exact (conj H (conj A (conj K (base_layout _ _ _ _ K W L)))).
Qed.
