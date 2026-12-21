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
From CppL Require Import NativeKernelOutputValues NativeKernelOutputDifference NativeKernelOutputDelivery.
Import ListNotations.
Local Open Scope Z_scope.

Definition constant_value out dst :=
  signed_value 128 (spelled (octets 16 out (dst+16))).

(* This observes the field immediately after each instruction write.
   Persistence of those fields in the final tree is a separate check. *)
Definition expression_at_writes ws out dst :=
  VObj C_Expression
    [(F_terms,VMap None (RInt (KU 32)) (RInt (KI 128)) (emitted_pairs ws));
     (F_constant,VInt (KI 128) (constant_value out dst))].

Lemma read_constant : forall s dst pc r z ip out target final,
  constant_bytes s dst pc r z (StoredExit ip out (Back target final)) ->
  constant_value out dst = z.
Proof.
  intros * Exit.
  destruct (delivered_bytes _ _ _ _ _ _ _ _ _ Exit) as (_ & _ & _ & _ & _ & Fields & _).
  symmetry. exact (proj2 (proj2 (proj2 Fields))).
Qed.

Local Opaque machine_at recorded_rows.

Theorem instruction_expression : forall s p q dst tls r t place n pc x y D keys bs offer
    visits ip out target final,
  input_rep s p q dst tls n r place t pc x y -> rows t = enc_terms D ->
  increasing D ->
  let services := screened s q keys (checked_regions bs offer) in
  machine_at s p q dst tls r services t place n =
    Some (visits,ConstantStop (StoredExit ip out (Back target final))) ->
  let ws := recorded_rows s p q dst tls r services t place n in
  expression_at_writes ws out dst = enc_expression (subtract_rows D []) (x-y).
Proof.
  intros * Input Rows Sort services Run ws.
  destruct (machine_difference _ _ _ _ _ _ _ _ _ _ _ _ _ keys bs offer _ _
    Input Rows Sort Run) as [_ Values].
  destruct (table_outcome_exact _ _ _ _ _ _ _ _ _ _ _ _
    (protect_offers keys (checked_regions bs offer)) _ _ Input Run) as [_ [_ [_ End]]].
  unfold expression_at_writes. fold services ws in Values.
  rewrite Values,(read_constant _ _ _ _ _ _ _ _ _ End). reflexivity.
Qed.

Definition returned_values E low under image V left right D x y
    s p q dst tls r t place n keys bs offer visits last :=
  let services := screened s q keys (checked_regions bs offer) in
  let ws := recorded_rows s p q dst tls r services t place n in
  machine_at s p q dst tls r services t place n = Some (visits,last) /\
  source_agrees E low under image V left right D x y last /\
  forall ip out target final, last = ConstantStop (StoredExit ip out (Back target final)) ->
    expression_at_writes ws out dst = enc_expression (subtract_rows D []) (x-y) /\
    forall start st os u v answer,
      history (State [] start) st -> memory st = V ->
      attempts E left right st os u -> In (Returned v answer) os ->
      answer = expression_success (expression_at_writes ws out dst).

Theorem region_values : forall E M G H cl ca h g bs im s p q dst N D pc x y tls r offer
    low under image V left right t place n,
  increasing D ->
  region_replay E M G H cl ca h g bs im s p q dst N D pc x y tls r offer
    low under image V left right t place n ->
  exists visits last,
    returned_values E low under image V left right D x y s p q dst tls r t place n
      (both_keys h g) (stack_blocks im) offer visits last.
Proof.
  intros * Sort ((_ & _ & _ & Input & _) & _ & Rows & vs & exit & Run & _ & _ & _ & _ & Agree & _).
  exists vs,exit. split;[exact Run|]. split;[exact Agree|]. intros ip out target final ->.
  pose proof (instruction_expression _ _ _ _ _ _ _ _ _ _ _ _ _ (both_keys h g)
    (stack_blocks im) offer _ _ _ _ _ Input Rows Sort Run) as Eq.
  split;[exact Eq|]. intros start st os u v answer Hist Mem Calls Member.
  pose proof (proj1 (proj2 (Agree start st Hist Mem) os u Calls)) as Matches.
  rewrite Eq. exact (proj2 (proj1 (Forall_forall _ _) Matches _ Member)).
Qed.
