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
Import ListNotations.
Local Open Scope Z_scope.


(* A witness of a normal machine return includes the result bytes and
   the source row scan. No caller-supplied tree or traversal is required. *)
Definition verified_return E M G H cl ca h g bs im s p q dst N D pc x y tls r offer
    low under image V left right t place n log actions m result :=
  exists visits ip out target final,
    let last := ConstantStop (StoredExit ip out (Back target final)) in
    machine_at s p q dst tls r
      (screened s q (both_keys h g) (checked_regions (stack_blocks im) offer)) t place n =
      Some (visits,last) /\
    nodes_in N None t /\ visits = tree_order place t /\ NoDup visits /\
    map (read_pair_at n) visits = enc_terms D /\
    byte_memory out /\ keeps_bytes (backing_blocks E cl ca bs im) m out /\
    containers_after E M G H cl ca h g bs im (StoredExit ip out (Back target final)) /\
    delivery_valid E s p q dst im place t log actions D x y pc r result last /\
    source_agrees E low under image V left right D x y last /\
    forall start st os u v answer,
      history (State [] start) st -> memory st = V ->
      attempts E left right st os u -> In (Returned v answer) os ->
      answer = expression_success (enc_expression (subtract_rows D []) (x-y)).

Local Opaque replay_subtraction read_result.

Lemma result_memory : forall s p q dst tls n r place t pc x y offer visits ip out target final,
  input_rep s p q dst tls n r place t pc x y ->
  machine_at s p q dst tls r offer t place n =
    Some (visits,ConstantStop (StoredExit ip out (Back target final))) ->
  byte_memory out.
Proof.
  intros * (Entry & _ & _ & [X _] & _) Run. unfold machine_at,guarded_subtraction in Run.
  exact (completed_memory s p q dst tls n r place t _ (cursor_bound t 3) (length (rows t))
    visits (StoredExit ip out (Back target final)) Entry (checked_services_framed place t offer)
    X (le_n _) Run).
Qed.

Local Opaque machine_at.

Theorem returned_region : forall E M G H cl ca h g bs im s p q dst N D pc x y tls r offer
    low under image V left right t place n log actions m result visits last,
  increasing D ->
  region_replay E M G H cl ca h g bs im s p q dst N D pc x y tls r offer
    low under image V left right t place n ->
  machine_at s p q dst tls r
    (screened s q (both_keys h g) (checked_regions (stack_blocks im) offer)) t place n =
    Some (visits,last) ->
  preserved_at_stop (backing_blocks E cl ca bs im) m last ->
  read_delivery E s p q dst im place t log actions D last = Some result ->
  verified_return E M G H cl ca h g bs im s p q dst N D pc x y tls r offer
    low under image V left right t place n log actions m result.
Proof.
  intros * Sorted (Live & Nodes & Rows & vs & exit & Same & Prefix & Unique & Outcome &
    Decision & Agree & Frame & Finish) Run Safe Read.
  rewrite Run in Same. injection Same as <- <-.
  pose proof (delivery_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sorted Decision Outcome Read) as Value.
  destruct last as [| | |[|ip out [|target final]]];try discriminate Read.
  destruct (Finish _ eq_refl) as [Pairs Post].
  destruct Live as (_ & _ & _ & Input & _).
  exists visits,ip,out,target,final.
  split;[exact Run|]. split;[exact Nodes|]. split;[exact (proj1 Outcome)|].
  split;[exact Unique|]. split;[exact Pairs|].
  split;[exact (result_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input Run)|].
  split;[exact Safe|]. split;[exact Post|]. split;[exact Value|]. split;[exact Agree|].
  intros start st os u v answer Hist Mem Calls Member.
  pose proof (proj1 (proj2 (Agree start st Hist Mem) os u Calls)) as Matches.
  exact (delivered_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Read
    (proj1 (Forall_forall _ _) Matches _ Member)).
Qed.
