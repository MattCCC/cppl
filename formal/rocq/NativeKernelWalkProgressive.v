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
From CppL Require Import NativeKernelWalkExtension.
From CppL Require Import NativeKernelWalkSameReplies.
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque run_cycle next_cursor.
Theorem loop_visits_head : forall answer limit fuel m r flag visits term,
  run_loop answer limit fuel m (AtInstruction 104 r flag) = Some (visits,term) ->
  exists rest, visits = r 15 :: rest.
Proof.
  intros answer limit [|fuel] m r flag visits term;[discriminate|].
  cbn [run_loop]. destruct (run_cycle answer m r) as [[p|pc u|n next]|];[| | |discriminate].
  - injection 1 as <- _. exists []. reflexivity.
  - injection 1 as <- _. exists []. reflexivity.
  - destruct (next_cursor n limit next) as [st|];[|discriminate].
    destruct (run_loop _ _ _ _ _) as [[xs exit]|];[|discriminate].
    injection 1 as <- _. exists xs. reflexivity.
Qed.

Theorem loop_prefix_extension : forall old new limit fuel k m st xs ys e f,
  extends_replies old new -> at_boundary st = true ->
  run_loop old limit fuel m st = Some (xs,e) ->
  run_loop new limit k m st = Some (ys,f) -> ordered_prefix xs ys.
Proof.
  intros old new limit fuel. induction fuel as [|fuel IH];intros k m [pc r flag|sym ret r] xs ys e f Ext B A C;
    try discriminate B;apply boundary_pc in B as [->| ->].
  - discriminate A.
  - rewrite loop_constant in A. injection A as <- _. exists ys. reflexivity.
  - destruct k as [|k];[discriminate C|].
    cbn [run_loop] in A. destruct (run_cycle old m r) as [[req|ip u|n next]|] eqn:Cycle;[| | |discriminate A].
    + injection A as <- _. destruct (loop_visits_head _ _ _ _ _ _ _ _ C) as [rest ->]. apply prefix_one.
    + injection A as <- _.
      rewrite (loop_error new limit k m r flag ip u (same_cycle _ _ _ _ _ Ext Cycle (fun h => h))) in C.
      injection C as <- _. apply prefix_refl.
    + destruct (next_cursor n limit next) as [state|] eqn:Step;[|discriminate A].
      destruct (run_loop old limit fuel n state) as [[tail last]|] eqn:T;[|discriminate A].
      injection A as <- <-.
      pose proof (same_cycle _ _ _ _ _ Ext Cycle (fun h => h)) as Next.
      rewrite (loop_next _ _ _ _ _ _ _ _ _ Next Step) in C.
      destruct (run_loop new limit k n state) as [[rest term]|] eqn:R;[|discriminate C].
      injection C as <- <-. apply prefix_prepend.
      exact (IH _ _ _ _ _ _ _ Ext (cursor_boundary _ _ _ _ Step) T R).
  - rewrite loop_constant in A. injection A as <- _. exists ys. reflexivity.
Qed.

Theorem table_prefix_extension : forall old new limit fuel k m r xs ys e f,
  extends_replies old new -> table_loop old limit fuel m r = Some (xs,e) ->
  table_loop new limit k m r = Some (ys,f) -> ordered_prefix xs ys.
Proof.
  intros * Ext. unfold table_loop,start_cursor. destruct (seek _ _ _) as [st|] eqn:S;[|discriminate].
  exact (loop_prefix_extension _ _ _ _ _ _ _ _ _ _ _ Ext (proj1 (seek_sound _ _ _ _ S))).
Qed.

Theorem visits_monotone : forall old new limit fuel k m r xs ys e f,
  extends_replies old new -> table_loop old limit fuel m r = Some (xs,e) ->
  table_loop new limit k m r = Some (ys,f) -> (length xs <= length ys)%nat.
Proof.
  intros * Ext A B. destruct (table_prefix_extension _ _ _ _ _ _ _ _ _ _ _ Ext A B) as [suffix ->].
  rewrite length_app. lia.
Qed.
