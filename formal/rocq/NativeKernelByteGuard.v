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
From CppL Require Import NativeKernelByteCoverage NativeKernelWalkFresh NativeKernelTableLiveBlocks.
Import ListNotations.
Local Open Scope Z_scope.


Definition checked_regions bs offer :=
  fresh_offers (protect_offers (reserved_words bs) offer).

Theorem region_protection : forall s q keys place t bs offer,
  protects (reserved_words bs)
    (checked_services place t (screened s q keys (checked_regions bs offer))).
Proof.
  intros * req u Hit. apply protected_services_exact in Hit as [Hit _].
  apply protected_services_exact in Hit as [Hit _].
  apply checked_services_exact in Hit as [[obs [Given Eq]] Frame].
  unfold checked_regions in Given. apply fresh_offers_exact in Given as [Given _].
  apply (protected_safe _ place t offer req u). apply checked_services_exact.
  split;[exists obs;exact (conj Given Eq)|exact Frame].
Qed.

Definition keeps_bytes bs (m bytes : bank) :=
  forall b, In b bs -> forall a, contains_byte b a -> bytes a = view m a.

Lemma byte_from_word : forall bytes m a,
  byte_memory bytes -> pack bytes (containing_word a) = m (containing_word a) ->
  bytes a = view m a.
Proof.
  intros * W Eq. rewrite <- (original_byte bytes a W).
  unfold view. unfold containing_word in Eq. now rewrite Eq.
Qed.

Lemma region_word : forall bs b a, In b bs -> contains_byte b a ->
  In (containing_word a) (reserved_words bs).
Proof.
  intros * Member Hit. apply reserved_words_exact. exists b,a. auto.
Qed.

Local Opaque replay_machine replay_subtraction replay_direct table_loop.

Theorem guarded_region : forall s x y dst tls m r place t answer limit fuel visits e bs,
  entry_tree s x y dst tls m r place t -> framed_replies place t answer ->
  protects (walk_words s y) answer -> protects (reserved_words bs) answer ->
  m x = 0 -> (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s x y dst m r) =
    Some (visits,ConstantStop e) ->
  (forall b, In b bs -> forall a, contains_byte b a -> outside_word s dst (containing_word a)) ->
  keeps_bytes bs m (last_bytes (as_stop e)).
Proof.
  intros * Entry Frame Save Region Empty Bound Run Far b Member a C.
  apply byte_from_word.
  - exact (completed_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Frame Empty Bound Run).
  - exact (guarded_external_words _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Frame Save Region
      Empty Bound Run _ (region_word _ _ _ Member C) (Far b Member a C)).
Qed.
