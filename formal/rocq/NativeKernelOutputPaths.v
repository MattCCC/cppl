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
From CppL Require Import NativeKernelOutputValues.
Import ListNotations.
Local Open Scope Z_scope.

Definition path_result E used answer D visits last ws :=
  match last with
  | AwaitClone _ _ => False
  | PendingService req => cut_safe E used answer D visits (MissingService req) ws
  | CoefficientStop pc u => cut_safe E used answer D visits (OverflowEdge pc u) ws
  | ConstantStop _ =>
    visits = map read_site ws /\ Forall2 wrote_row D ws /\
    emitted_pairs ws = enc_terms (subtract_rows D []) /\ stores_placed E used D ws
  end.

Local Opaque checked_services machine_at recorded_rows.

Theorem instruction_paths : forall s p q dst tls r t place n pc x y D keys bs offer E used
    visits last, input_rep s p q dst tls n r place t pc x y -> rows t = enc_terms D ->
  increasing D -> In null_block used -> row_decision D x y visits last ->
  let services := screened s q keys (checked_regions bs offer) in
  machine_at s p q dst tls r services t place n = Some (visits,last) ->
  path_result E used (checked_services place t services) D visits last
    (recorded_rows s p q dst tls r services t place n).
Proof.
  intros * Input Rows Sort Null Decision services Run.
  pose proof (screened_inserts s q keys place t (protect_offers (reserved_words bs) offer)) as Fresh.
  destruct last as [ip c|req|ip u|e].
  - exact Decision.
  - exact (protect_cut _ _ _ _ _ _ _ Null Fresh
      (interrupted_difference _ _ _ _ _ _ _ _ _ _ _ _ _ keys bs offer visits
        (MissingService req) Input Rows Sort Run)).
  - exact (protect_cut _ _ _ _ _ _ _ Null Fresh
      (interrupted_difference _ _ _ _ _ _ _ _ _ _ _ _ _ keys bs offer visits
        (OverflowEdge ip u) Input Rows Sort Run)).
  - destruct (machine_difference _ _ _ _ _ _ _ _ _ _ _ _ _ keys bs offer _ _
      Input Rows Sort Run) as [Writes Values].
    destruct (machine_stores _ _ _ _ _ _ _ _ _ _ _ _ Run) as [Sites Path].
    split;[exact Sites|]. split;[exact Writes|]. split;[exact Values|].
    exact (place_path _ _ _ _ _ _ _ _ _ Null Writes Path).
Qed.

Definition all_stops E s p q dst tls r t place n pc x y D keys bs offer used :=
  let services := screened s q keys (checked_regions bs offer) in
  exists visits last,
    machine_at s p q dst tls r services t place n = Some (visits,last) /\
    ordered_prefix visits (tree_order place t) /\ NoDup visits /\
    row_decision D x y visits last /\
    path_result E used (checked_services place t services) D visits last
      (recorded_rows s p q dst tls r services t place n) /\
    forall ip out target final, last = ConstantStop (StoredExit ip out (Back target final)) ->
      ip = 407 /\ target = pc /\ preserved_registers s dst r final /\
      expression_at_writes (recorded_rows s p q dst tls r services t place n) out dst =
        enc_expression (subtract_rows D []) (x-y).

Theorem paths_from_entry : forall E s p q dst tls r t place n pc x y D keys bs offer used,
  input_rep s p q dst tls n r place t pc x y -> rows t = enc_terms D -> increasing D ->
  In null_block used ->
  replay_values s p q dst tls r t place n pc x y D keys bs offer E used ->
  all_stops E s p q dst tls r t place n pc x y D keys bs offer used.
Proof.
  intros * Input Rows Sort Null (vs & last & Run & Prefix & Unique & Decision & End & _).
  exists vs,last. split;[exact Run|]. split;[exact Prefix|]. split;[exact Unique|].
  split;[exact Decision|]. split.
  - exact (instruction_paths _ _ _ _ _ _ _ _ _ _ _ _ _ keys bs offer E used _ _
      Input Rows Sort Null Decision Run).
  - intros ip out target final ->.
    destruct (delivered_bytes _ _ _ _ _ _ _ _ _ (proj2 End)) as (Site & Target & Saved & _).
    split;[exact Site|]. split;[exact Target|]. split;[exact Saved|].
    exact (instruction_expression _ _ _ _ _ _ _ _ _ _ _ _ _ keys bs offer _ _ _ _ _
      Input Rows Sort Run).
Qed.
