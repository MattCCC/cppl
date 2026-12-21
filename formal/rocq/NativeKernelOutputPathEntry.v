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
From CppL Require Import NativeKernelWalkFresh NativeKernelWalkFreshStep NativeKernelWalkFirstBad NativeKernelWalkThrough.
From CppL Require Import NativeKernelWalkCheckedRows NativeKernelLinear NativeKernelSubtractDiagnostic NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelRowFault NativeKernelFaultPersistence NativeKernelFirstFault NativeKernelFaultDecision.
From CppL Require Import LinearCanonical.
From CppL Require Import NativeKernelWalkDiagnosis NativeKernelPredictDiagnostic.
From CppL Require Import NativeKernelWalkDecision NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelMemoryEntry NativeKernelExpressionRead NativeKernelExpressionExit NativeKernelSourceDiagnosis NativeKernelScannedSubtraction.
From CppL Require Import NativeExecution NativeKernelInterface NativeKernelLogic.
From CppL Require Import NativeKernelContainerOffsets NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelBufferPointers.
From CppL Require Import NativeKernelBufferIndex NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader NativeKernelBufferResident NativeKernelBufferAccess.
From CppL Require Import NativeKernelFrameBufferShared NativeKernelBufferMapped NativeKernelBufferLedger NativeKernelFrameBufferContext.
From CppL Require Import NativeKernelChecker NativeKernelBufferStacks NativeKernelBufferCeiling NativeKernelNodeSearch.
From CppL Require Import NativeKernelNodeCapacity NativeKernelBufferStackRoom NativeKernelBufferStackAccess NativeKernelBufferProjection.
From CppL Require Import NativeKernelBufferStackFrame NativeKernelTableCaptured NativeKernelContainerMemory.
From CppL Require Import NativeKernelWalkHeaderFrame NativeKernelWalkExternal NativeKernelWalkOutside NativeKernelWalkOutput NativeKernelTableTerminals.
From CppL Require Import NativeKernelContainerExit NativeKernelContainerBoot.
From CppL Require Import NativeKernelWalkAttempts NativeKernelContainerProbe.
From CppL Require Import NativeKernelContainerAgreement NativeKernelByteCoverage NativeKernelByteInstall NativeKernelByteGuard NativeKernelBytePause NativeKernelByteStops NativeKernelContainerBytes.
From CppL Require Import NativeKernelByteAgreement NativeKernelContainerCapacity NativeKernelBackingBytes.
From CppL Require Import NativeKernelByteProbe NativeKernelOutputFacts NativeKernelOutputResult NativeKernelOutputZeros.
From CppL Require Import NativeKernelOutputDelivery.
From CppL Require Import NativeKernelOutputReturn.
From CppL Require Import NativeKernelOutputScope NativeKernelOutputPool NativeKernelOutputActions NativeKernelOutputTransient.
From CppL Require Import NativeKernelOutputScan NativeKernelOutputWriteCheck NativeKernelOutputWriteLog NativeKernelOutputWritePath NativeKernelOutputWrites NativeKernelOutputMachineWrites NativeKernelAllocationLog NativeKernelAllocationState NativeKernelWalkOffers.
From CppL Require Import NativeKernelOutputPlacedStores NativeKernelOutputCoefficients NativeKernelOutputDifference NativeKernelWalkProtected NativeKernelWalkDecision NativeKernelWalkCheckedRows NativeKernelWalkFresh.
From CppL Require Import NativeKernelOutputCutInventory NativeKernelOutputPartialDifference NativeKernelOutputInterruption NativeKernelOutputExpression NativeKernelOutputPendingGrant NativeKernelOutputPendingBytes.
From CppL Require Import NativeKernelOutputValues NativeKernelOutputPaths.
Import ListNotations.
Local Open Scope Z_scope.

(* The only machine input requirements are executable checks on
   the ABI, the caller image and the startup request. *)
Theorem scanned_paths : forall E low under image V left right x D y
    s prior p q dst M a raw pc t place n thread registers keys bs offer,
  output_space E [] [] = true ->
  scan_operands E low under image V left right = Some (([],x),(D,y)) ->
  boot E s prior p q dst M a D (as_words raw) pc x y = Started t place n ->
  let tls := as_words thread in
  let r := register_file registers in
  let used := map (node_at E) (tree_order place t) ++ caller_reserve s prior p q in
  nodes_in M None t /\ rows t = enc_terms D /\
  all_stops E s p q dst tls r t place n pc x y D keys bs offer used.
Proof.
  intros * Abi Scan Start tls r used.
  destruct (started_values E low under image V left right x D y s prior p q dst M a raw pc
    t place n thread registers
    keys bs offer Abi Scan Start) as [Nodes [Rows Values]].
  split;[exact Nodes|]. split;[exact Rows|].
  apply output_space_exact in Abi as [Abi _]. apply node_abi_match in Abi.
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan) as [_ [(_ & Fit & Sorted & _) _]].
  destruct (started_rep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tls r Abi Fit Sorted
    (valid_words raw) (valid_registers registers) (valid_words thread 40) Start) as [Input _].
  eapply paths_from_entry;[exact Input|exact Rows|exact Sorted| |exact Values].
  unfold used. apply in_or_app. right. now left.
Qed.

Definition path_probe E M G H cl ca :=
  forall low under image V left right x D y
    h g prior raw s p q dst N a pc thread registers offer im t place n,
    scan_operands E low under image V left right = Some (([],x),(D,y)) ->
    let bs := allocations image ++ prior in
    stack_site h g bs = true ->
    project_stacks E M G H cl ca h g bs (as_words raw) = Some im ->
    accepted_layout E s im p q dst = true ->
    boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y = Started t place n ->
    let tls := as_words thread in
    let r := register_file registers in
    let keys := both_keys h g in
    let blocks := stack_blocks im in
    let used := live_during E s p q dst im place t in
    all_stops E s p q dst tls r t place n pc x y D keys blocks offer used /\
    exists visits last,
      returned_values E low under image V left right D x y s p q dst tls r t place n
        keys blocks offer visits last /\
      preserved_at_stop (backing_blocks E cl ca bs im) (as_words raw) last.

Local Opaque machine_at.

Theorem paths_from_bytes : forall E M G H cl ca,
  byte_probe E M G H cl ca -> path_probe E M G H cl ca.
Proof.
  intros * [_ Probe] low under image V left right x D y h g prior raw s p q dst N a pc
    thread registers offer im t place n Scan bs Site Built Layout Start tls r keys blocks used.
  destruct (Probe low under image V left right x D y h g prior (as_words raw) s p q dst N a pc tls r
    offer im t place n Scan
    (valid_words raw) (valid_registers registers) (valid_words thread 40) Site Built Layout Start)
    as [Replay Safe].
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan) as [_ [(_ & Fit & Sort & _) _]].
  destruct (region_values E M G H cl ca h g bs im s p q dst N D pc x y tls r offer
    low under image V left right t place n Sort Replay)
    as (visits & last & Values).
  pose proof (proj1 Values) as Run. split.
  - destruct Replay as ((_ & _ & _ & Input & _) & _ & Rows & _).
    assert (Null : In null_block used) by (unfold used,live_during;apply in_or_app;right;now left).
    apply (paths_from_entry E s p q dst tls r t place n pc x y D keys blocks offer used
      Input Rows Sort Null).
    exact (replay_values_sound E s used p q dst tls r t place n pc x y D keys blocks
        offer visits last Input Rows Fit Sort Null Run).
  - exists visits,last. exact (conj Values (Safe _ _ Run)).
Qed.
