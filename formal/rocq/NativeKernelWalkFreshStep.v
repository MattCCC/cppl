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
From CppL Require Import NativeKernelWalkFresh.
Import ListNotations.
Local Open Scope Z_scope.


Definition negatable v := fits_i128 (-v).

Local Opaque run_cycle replay_row.

Theorem fresh_overflow : forall answer m r s, inserts_zero answer ->
  answer (insert_request m r) = Some s ->
  ((exists u, replay_row s = Some (RowOverflow 442 u)) <-> ~negatable (read_wide m (r 15))).
Proof.
  intros * Zero Hit. rewrite (row_overflow_exact _ (proj1 (Zero _ _ _ Hit))).
  rewrite (fresh_delta _ _ _ _ Zero Hit). reflexivity.
Qed.

Theorem fresh_removal : forall answer m r s, inserts_zero answer ->
  answer (insert_request m r) = Some s ->
  ((exists args u, replay_row s = Some (RowRemove 163 args u)) <-> read_wide m (r 15) = 0).
Proof.
  intros * Zero Hit. rewrite (row_remove_exact _ (proj1 (Zero _ _ _ Hit))).
  pose proof (fresh_delta _ _ _ _ Zero Hit) as Diff. unfold coefficient_delta in Diff. lia.
Qed.

Theorem fresh_nonzero : forall answer m r s, inserts_zero answer ->
  answer (insert_request m r) = Some s ->
  ((exists next u, replay_row s = Some (RowAdvance 163 next u)) <->
    negatable (read_wide m (r 15)) /\ read_wide m (r 15) <> 0).
Proof.
  intros * Zero Hit. rewrite (row_advance_exact _ (proj1 (Zero _ _ _ Hit))).
  rewrite (fresh_delta _ _ _ _ Zero Hit). unfold negatable. split;intros [A B];split;[exact A|lia|exact A|lia].
Qed.

Theorem advance_in_range : forall answer m r n v, inserts_zero answer ->
  run_cycle answer m r = Some (AdvanceFrom n v) -> negatable (read_wide m (r 15)).
Proof.
  intros * Zero Run. destruct (answer (insert_request m r)) as [s|] eqn:Hit.
  - destruct (in_kind (KI 128) (-read_wide m (r 15))) eqn:Test.
    + exact (proj1 (fits_i128_exact _) Test).
    + assert (Bad : ~ negatable (read_wide m (r 15))).
      { unfold negatable. rewrite <- fits_i128_exact,Test. discriminate. }
      destruct (proj2 (fresh_overflow _ _ _ _ Zero Hit) Bad) as [u Over].
      rewrite (cycle_overflow _ _ _ _ _ _ Hit Over) in Run. discriminate Run.
  - rewrite (missing_insert _ _ _ Hit) in Run. discriminate Run.
Qed.

Theorem stopped_out_of_range : forall place t answer m r pc u,
  framed_replies place t answer -> inserts_zero answer -> linked_tree m place 0 t ->
  run_cycle answer m r = Some (CoefficientError pc u) ->
  pc = 442 /\ ~negatable (read_wide m (r 15)) /\
  exists s, answer (insert_request m r) = Some s /\
    read_pair_at (mem s) (regs s 0) = (fst (read_pair_at m (r 15)),VInt (KI 128) 0) /\
    read_wide (mem u) (regs s 0) = convert (KI 128) (-read_wide m (r 15)).
Proof.
  intros * Fr Zero Tree Run.
  destruct (cycle_failed _ _ _ _ _ _ _ Fr Tree Run) as (Pc & s & Hit & Bad & Stored).
  rewrite (fresh_delta _ _ _ _ Zero Hit) in Bad,Stored. split;[exact Pc|].
  split;[exact Bad|]. exists s. exact (conj Hit (conj (inserted_pair _ _ _ _ Zero Hit) Stored)).
Qed.

Theorem waiting_after_insert : forall answer m r req s, inserts_zero answer ->
  answer (insert_request m r) = Some s -> run_cycle answer m r = Some (WaitingFor req) ->
  read_wide m (r 15) = 0 /\ callee req = RemoveSymbol /\ answer req = None.
Proof.
  intros * Zero Hit Run. pose proof (proj1 (Zero _ _ _ Hit)) as W.
  destruct (row_execution _ W) as (e & Row & _).
  pose proof (row_exit_addresses _ _ W Row) as Pc.
  destruct e as [pc u|pc args u|pc next u];cbn in Pc;subst pc.
  - rewrite (cycle_overflow _ _ _ _ _ _ Hit Row) in Run. discriminate Run.
  - destruct (answer (erase_request u args)) as [v|] eqn:Erase.
    + rewrite (supplied_remove _ _ _ _ _ _ _ Hit Row Erase) in Run. discriminate Run.
    + rewrite (missing_remove _ _ _ _ _ _ Hit Row Erase) in Run. injection Run as <-.
      split;[apply (proj1 (fresh_removal _ _ _ _ Zero Hit));now exists args,u|].
      exact (conj eq_refl Erase).
  - rewrite (cycle_nonzero _ _ _ _ _ _ Hit Row) in Run. discriminate Run.
Qed.
