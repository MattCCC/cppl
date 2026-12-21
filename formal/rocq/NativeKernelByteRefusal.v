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
From CppL Require Import NativeKernelByteGuard.
From CppL Require Import NativeKernelBytePause.
Import ListNotations.
Local Open Scope Z_scope.


(* Even a read-only reply must be rejected when it directs a later
   coefficient store into a reserved byte. *)
Definition avoids_delta bs p :=
  forall b, In b bs -> forall a, contains_byte b a -> ~ (p+16 <= a < p+32).

Lemma coefficient_word : forall p a, field_fits p ->
  (p+16 <= a < p+32 <->
   containing_word a = offset p 16 \/ containing_word a = offset p 24).
Proof.
  intros * Fit. destruct (field_offsets p Fit) as (L & H & A & B).
  rewrite L,H. split.
  - intros Bounds. destruct (Z_lt_ge_dec a (p+24)).
    + left. apply containing_word_unique;[exact A|lia].
    + right. apply containing_word_unique;[exact B|lia].
  - pose proof (proj2 (containing_word_bounds a)). lia.
Qed.

Theorem delta_separation : forall bs p, field_fits p ->
  (away_from_writes (reserved_words bs) p <-> avoids_delta bs p).
Proof.
  intros * Fit. split.
  - intros Guard b I a C Range.
    destruct (Guard _ (region_word _ _ _ I C)) as [L H].
    apply (coefficient_word _ _ Fit) in Range. tauto.
  - intros Clear w Member. apply reserved_words_exact in Member as (b&a&I&C&<-).
    specialize (Clear _ I _ C). rewrite (coefficient_word _ _ Fit) in Clear. tauto.
Qed.

Theorem checked_response_memory : forall s q keys place t bs offer req state,
  checked_services place t (screened s q keys (checked_regions bs offer)) req = Some state ->
  keeps_bytes bs (request_mem req) (view (mem state)) /\
  (callee req = InsertSymbol -> avoids_delta bs (regs state 0)).
Proof.
  intros * Hit. destruct (region_protection _ _ _ _ _ _ _ req state Hit) as [_ [Keep Safe]].
  split.
  - apply from_words. intros b I a C. exact (Keep _ (region_word _ _ _ I C)).
  - intros Kind. rewrite Kind in Safe.
    destruct (checked_services_framed _ _ _ _ _ Hit) as [_ [_ [_ How]]].
    rewrite Kind in How. exact (proj1 (delta_separation _ _ (proj1 How)) Safe).
Qed.

Theorem corrupt_response_rejected : forall s q keys place t bs offer req obs b a,
  In b bs -> contains_byte b a -> offer req = Some obs ->
  (view (mem (returned obs)) a <> view (request_mem req) a \/
    (callee req = InsertSymbol /\ regs (returned obs) 0 + 16 <= a < regs (returned obs) 0 + 32)) ->
  checked_services place t (screened s q keys (checked_regions bs offer)) req = None.
Proof.
  intros * Member C Given Bad.
  destruct (checked_services place t (screened s q keys (checked_regions bs offer)) req) as [state|] eqn:Hit;[|reflexivity].
  destruct (checked_response_memory _ _ _ _ _ _ _ _ _ Hit) as [Keep Safe].
  apply protected_services_exact in Hit as [Hit _]. apply protected_services_exact in Hit as [Hit _].
  apply checked_services_exact in Hit as [[u [Reply Eq]] _].
  unfold checked_regions in Reply. apply fresh_offers_exact in Reply as [Reply _].
  unfold protect_offers in Reply. rewrite Given in Reply.
  destruct (check_protected (reserved_words bs) req (returned obs));[|discriminate Reply]. injection Reply as <-. subst state.
  exfalso. destruct Bad as [Diff|[Kind Range]].
  - exact (Diff (Keep _ Member _ C)).
  - exact (Safe Kind _ Member _ C Range).
Qed.

Example one_byte_tail :
  reserved_words [NativeCxxRepresentation.Block 15 2] = [8;16].
Proof. reflexivity. Qed.

Example empty_at_edge :
  reserved_words [NativeCxxRepresentation.Block 15 0] = [].
Proof. reflexivity. Qed.

Example inserted_high_edge :
  ~ avoids_delta [NativeCxxRepresentation.Block 47 1] 16.
Proof.
  intros Safe. apply (Safe _ (or_introl eq_refl) 47).
  - unfold contains_byte. cbn [NativeCxxRepresentation.base extent]. lia.
  - lia.
Qed.
