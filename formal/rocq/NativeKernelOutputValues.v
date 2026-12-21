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
Import ListNotations.
Local Open Scope Z_scope.

Definition replay_values s p q dst tls r t place n pc x y D keys bs offer E used :=
  let services := screened s q keys (checked_regions bs offer) in
  exists visits last,
    machine_at s p q dst tls r services t place n = Some (visits,last) /\
    ordered_prefix visits (tree_order place t) /\ NoDup visits /\
    row_decision D x y visits last /\
    table_outcome s q dst r pc x y place t (protect_offers keys (checked_regions bs offer)) visits last /\
    forall e, last = ConstantStop e ->
      let ws := recorded_rows s p q dst tls r services t place n in
      visits = map read_site ws /\ Forall2 wrote_row D ws /\
      emitted_pairs ws = enc_terms (subtract_rows D []) /\
      stores_placed E used D ws.

Local Opaque checked_services replay_subtraction machine_at machine_writes.

Theorem replay_values_sound : forall E s used p q dst tls r t place n pc x y D
    keys bs offer visits last,
  input_rep s p q dst tls n r place t pc x y -> rows t = enc_terms D ->
  rows_fit D -> increasing D -> In null_block used ->
  machine_at s p q dst tls r (screened s q keys (checked_regions bs offer)) t place n =
    Some (visits,last) ->
  replay_values s p q dst tls r t place n pc x y D keys bs offer E used.
Proof.
  intros * Input Rows Fit Sorted Null Run. unfold replay_values. cbv zeta.
  destruct (table_outcome_exact _ _ _ _ _ _ _ _ _ _ _ _ (protect_offers keys (checked_regions bs offer))
    _ _ Input Run) as [Prefix [Unique End]].
  pose proof (source_rows_checked s p q dst tls n r place t pc x y D keys
    (protect_offers (reserved_words bs) offer) visits last Input Rows Run) as Status.
  exists visits,last. split;[exact Run|]. split;[exact Prefix|]. split;[exact Unique|].
  split;[exact (row_decision_exact _ _ _ _ _ _ _ _ _ _ _ _ _ Sorted Fit Status End)|].
  split;[exact End|]. intros e ->.
  destruct (machine_difference _ _ _ _ _ _ _ _ _ _ _ _ _ keys bs offer _ _
    Input Rows Sorted Run) as [Writes Values].
  destruct (machine_stores _ _ _ _ _ _ _ _ _ _ _ _ Run) as [Sites Path].
  split;[exact Sites|]. split;[exact Writes|]. split;[exact Values|].
  exact (place_path _ _ _ _ _ _ _ _ _ Null Writes Path).
Qed.

(* From a decoded operand image and a successful boot, derive the
   machine input invariant, an execution and the arithmetic decision.
   No final table or expected-result checker occurs in the premises. *)
Theorem started_values : forall E low under image V left right x D y
    s prior p q dst M a raw pc t place n thread registers keys bs offer,
  output_space E [] [] = true ->
  scan_operands E low under image V left right = Some (([],x),(D,y)) ->
  boot E s prior p q dst M a D (as_words raw) pc x y = Started t place n ->
  let tls := as_words thread in
  let r := register_file registers in
  let used := map (node_at E) (tree_order place t) ++ caller_reserve s prior p q in
  nodes_in M None t /\ rows t = enc_terms D /\
  replay_values s p q dst tls r t place n pc x y D keys bs offer E used.
Proof.
  intros * Abi Scan Start tls r used.
  apply output_space_exact in Abi as [Abi _]. apply node_abi_match in Abi.
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan) as [_ [(_ & Fit & Sorted & _) _]].
  destruct (started_rep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tls r Abi Fit Sorted
    (valid_words raw) (valid_registers registers) (valid_words thread 40) Start)
    as (Input & Nodes & Rows).
  destruct (started_machine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tls r
    (screened s q keys (checked_regions bs offer)) Abi Fit Sorted
    (valid_words raw) (valid_registers registers) (valid_words thread 40) Start)
    as (visits & last & Run & _).
  split;[exact Nodes|]. split;[exact Rows|].
  eapply replay_values_sound;[exact Input|exact Rows|exact Fit|exact Sorted| |exact Run].
  unfold used. apply in_or_app. right. now left.
Qed.
