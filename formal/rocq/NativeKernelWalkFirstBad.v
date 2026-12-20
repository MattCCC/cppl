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
From CppL Require Import NativeKernelWalkLoopFinish NativeKernelWalkReplayScan NativeKernelWalkTerminalSource.
From CppL Require Import NativeKernelWalkPrefixState.
From CppL Require Import NativeKernelWalkMachine.
From CppL Require Import NativeKernelWalkMachineTotal.
From CppL Require Import NativeKernelWalkFullReport NativeKernelSysvClassification.
From CppL Require Import NativeKernelWalkCheck NativeKernelWalkServiceGuard NativeKernelWalkOffers NativeKernelWalkSummary.
From CppL Require Import NativeKernelWalkGuarded.
From CppL Require Import NativeKernelWalkProtected NativeKernelWalkKeptWords NativeKernelWalkSaveWords.
From CppL Require Import NativeKernelWalkEpilogue NativeKernelWalkOriginal NativeKernelSysvReadout.
From CppL Require Import NativeKernelWalkResult NativeKernelTableLoaded.
From CppL Require Import NativeKernelOrderedTableStorage NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking.
From CppL Require Import NativeKernelPhysicalNodes NativeKernelTableRegion NativeKernelTableLayout NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan NativeKernelTableBuild NativeKernelTableLinked.
From CppL Require Import NativeKernelTableDeploy NativeKernelTableBind NativeKernelOrderedTableHistory NativeKernelTableRead.
From CppL Require Import NativeKernelExpressionScan NativeKernelTableCaller NativeKernelImageStorage NativeKernelTableExtract.
From CppL Require Import NativeKernelTablePrepared NativeKernelTableBoot NativeKernelTableStarted.
From CppL Require Import NativeKernelTableTerminals NativeKernelWalkExternal NativeKernelWalkOutside NativeKernelWalkOutput.
From CppL Require Import NativeKernelWalkFresh NativeKernelWalkFreshStep.
Import ListNotations.
Local Open Scope Z_scope.


Definition prefix_values values terminal :=
  match terminal with
  | AtConstant _ _ => Forall negatable values
  | AwaitTable req => exists prior z, values = prior ++ [z] /\
      Forall negatable prior /\ (callee req = RemoveSymbol -> z = 0)
  | RowErrorEdge _ _ => exists prior z, values = prior ++ [z] /\
      Forall negatable prior /\ ~negatable z
  end.

Theorem prefix_values_cons : forall v vs out,
  negatable v -> prefix_values vs out -> prefix_values (v::vs) out.
Proof.
  intros * Good Rest. destruct out;cbn [prefix_values] in *;try now constructor.
  all: destruct Rest as (prior & z & -> & All & Last);exists (v::prior),z;
    split;[reflexivity|];split;[now constructor|exact Last].
Qed.

Lemma sublist_maps : forall (f g : Z -> Z) xs ys, incl xs ys ->
  map f ys = map g ys -> map f xs = map g xs.
Proof.
  intros * Sub Eq. apply map_ext_in. intros a InA.
  destruct (in_split a ys (Sub a InA)) as [ls [rs ->]].
  apply (f_equal (fun l => nth_error l (length ls))) in Eq.
  rewrite !map_app in Eq. rewrite !nth_error_app2 in Eq by (rewrite length_map;lia).
  rewrite !length_map,Nat.sub_diag in Eq. now injection Eq.
Qed.

Local Opaque run_cycle next_cursor start_cursor.

Theorem walked_values : forall place t answer limit fuel m st xs terminal,
  framed_replies place t answer -> inserts_zero answer -> linked_tree m place 0 t ->
  at_boundary st = true -> incl xs (tree_order place t) ->
  run_loop answer limit fuel m st = Some (xs,terminal) ->
  prefix_values (map (read_wide m) xs) terminal.
Proof.
  intros place t answer limit fuel. induction fuel as [|fuel IH];
    intros m [pc r zf|sym ret r] xs term Fr Zero Tree B Sub Run;
    try discriminate B;apply boundary_pc in B as [->| ->].
  - discriminate Run.
  - rewrite loop_constant in Run. injection Run as <- <-. constructor.
  - cbn [run_loop] in Run. destruct (run_cycle answer m r) as [[req|ip u|n next]|] eqn:C;
      [| | |discriminate Run].
    + injection Run as <- <-. exists [],(read_wide m (r 15)). split;[reflexivity|].
      split;[constructor|]. intros Remove.
      destruct (answer (insert_request m r)) as [s|] eqn:Ins.
      * exact (proj1 (waiting_after_insert _ _ _ _ _ Zero Ins C)).
      * rewrite (missing_insert _ _ _ Ins) in C. injection C as <-. discriminate Remove.
    + injection Run as <- <-. exists [],(read_wide m (r 15)). split;[reflexivity|].
      split;[constructor|]. exact (proj1 (proj2 (stopped_out_of_range _ _ _ _ _ _ _ Fr Zero Tree C))).
    + destruct (next_cursor n limit next) as [s|] eqn:N;[|discriminate Run].
      destruct (run_loop answer limit fuel n s) as [[ys last]|] eqn:Step;[|discriminate Run].
      injection Run as <- <-.
      assert (Tail : incl ys (tree_order place t)) by (intros a I;apply Sub;now right).
      destruct (cycle_frame _ _ _ _ _ _ _ Fr Tree C) as (Linked & _ & _ & Same).
      cbn [map]. apply prefix_values_cons;[exact (advance_in_range _ _ _ _ _ Zero C)|].
      rewrite <- (sublist_maps _ _ _ _ Tail Same).
      exact (IH _ _ _ _ Fr Zero Linked (cursor_boundary _ _ _ _ N) Tail Step).
  - rewrite loop_constant in Run. injection Run as <- <-. constructor.
Qed.

Theorem table_values : forall place t answer limit fuel m r xs term,
  framed_replies place t answer -> inserts_zero answer -> linked_tree m place 0 t ->
  ordered_prefix xs (tree_order place t) ->
  table_loop answer limit fuel m r = Some (xs,term) ->
  prefix_values (map (read_wide m) xs) term.
Proof.
  intros * Fr Zero Tree [rest Eq] Done. unfold table_loop in Done.
  destruct (start_cursor m limit r) as [st|] eqn:S;[|discriminate Done].
  assert (Sub : incl xs (tree_order place t)).
  { rewrite Eq. intros a I. apply in_or_app. now left. }
  exact (walked_values _ _ _ _ _ _ _ _ _ Fr Zero Tree (proj1 (seek_sound _ _ _ _ S)) Sub Done).
Qed.
