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
From CppL Require Import NativeKernelWalkResult NativeKernelTableLiveBlocks NativeKernelContainerCapacity.
From CppL Require Import NativeKernelOrderedTableStorage NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking.
From CppL Require Import NativeKernelPhysicalNodes NativeKernelTableRegion NativeKernelTableLayout NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan NativeKernelTableBuild NativeKernelTableLinked.
From CppL Require Import NativeKernelTableDeploy NativeKernelTableBind NativeKernelOrderedTableHistory NativeKernelTableRead.
From CppL Require Import NativeKernelExpressionScan NativeKernelTableCaller NativeKernelImageStorage NativeKernelTableExtract.
From CppL Require Import NativeKernelTablePrepared NativeKernelTableBoot NativeKernelTableStarted NativeKernelTableLoaded.
From CppL Require Import NativeKernelContainerOffsets NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelBufferPointers.
From CppL Require Import NativeKernelBufferIndex NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader NativeKernelBufferResident NativeKernelBufferAccess.
From CppL Require Import NativeKernelFrameBufferShared NativeKernelBufferMapped NativeKernelBufferLedger NativeKernelFrameBufferContext.
From CppL Require Import NativeKernelChecker NativeKernelBufferStacks NativeKernelBufferCeiling NativeKernelNodeSearch.
From CppL Require Import NativeKernelNodeCapacity NativeKernelBufferStackRoom NativeKernelBufferStackAccess NativeKernelBufferProjection.
From CppL Require Import NativeKernelBufferStackFrame NativeKernelTableCaptured NativeKernelContainerMemory.
From CppL Require Import NativeKernelWalkHeaderFrame NativeKernelWalkExternal NativeKernelWalkOutside NativeKernelWalkOutput NativeKernelTableTerminals.
From CppL Require Import NativeKernelContainerExit NativeKernelWalkFresh NativeKernelByteCoverage NativeKernelByteInstall NativeKernelByteGuard.
From CppL Require Import NativeKernelBytePause NativeKernelContainerBytes.
From CppL Require Import NativeKernelByteStops.
From Stdlib Require Import Permutation.
Import ListNotations.
Local Open Scope Z_scope.

(* Outside the two headers, compare against the input to project_stacks.
   Neither the padding nor the first and last partial words need a type. *)
Definition backing_blocks E cl ca bs im :=
  let locals :=
    match local_data im with
    | None => bs
    | Some _ => array_region E binders (local_start im) cl :: bs
    end in
  match premise_data im with
  | None => locals
  | Some _ => array_region E hypotheses (premise_start im) ca :: locals
  end.

Theorem separate_headers : forall E M G H cl ca h g bs im,
  stacks_resident E M G H cl ca h g bs im ->
  Permutation (header_region g :: header_region h :: backing_blocks E cl ca bs im)
    (stack_blocks im).
Proof.
  intros * (_ & _ & Ledger & _). rewrite Ledger.
  unfold backing_blocks,stored_blocks.
  destruct (premise_data im), (local_data im).
  - eapply Permutation_trans;[|apply perm_swap]. apply perm_skip.
    eapply Permutation_trans;[apply perm_swap|apply perm_skip;apply perm_swap].
  - eapply Permutation_trans;[apply perm_skip;apply perm_swap|apply perm_swap].
  - apply perm_skip. apply perm_swap.
  - reflexivity.
Qed.

Lemma header_edge : forall h m p size cap a, header_fits h ->
  ~contains_byte (header_region h) a ->
  header_set m h p size cap (containing_word a) = m (containing_word a).
Proof.
  intros * [_ [_ Alignment]] Away.
  unfold contains_byte,header_region in Away.
  cbn [NativeCxxRepresentation.base extent] in Away.
  pose proof (containing_word_away a h 32 Alignment ltac:(exists 4;reflexivity) ltac:(lia)).
  apply header_other;lia.
Qed.

Theorem projected_edge : forall E M G H cl ca h g bs im m,
  stacks_resident E M G H cl ca h g bs im ->
  project_stacks E M G H cl ca h g bs m = Some im ->
  forall b, In b (backing_blocks E cl ca bs im) -> forall z, contains_byte b z ->
    stack_words im (containing_word z) = m (containing_word z).
Proof.
  intros * Live Built b I z C. pose proof (separate_headers _ _ _ _ _ _ _ _ _ _ Live) as P.
  destruct Live as [[_ [HF _]] [[_ [GF _]] [_ [sorted [D L]]]]].
  assert (Dis : disjoint (header_region g :: header_region h :: backing_blocks E cl ca bs im)).
  { exists sorted. exact (conj (Permutation_trans P D) L). }
  pose proof (rest_avoids _ _ b z Dis (or_intror I) C) as Right.
  pose proof (rest_avoids _ _ b z (rest_live _ _ Dis) I C) as Left.
  unfold project_stacks in Built. destruct (place_buffer _ _ _ _ _ _ _) as [[[d p] rest]|];[|discriminate Built].
  destruct (place_buffer _ _ _ _ _ _ _) as [[[f q] blocks]|];[|discriminate Built].
  injection Built as <-. cbn [stack_words].
  rewrite (header_edge _ _ _ _ _ _ GF Right). exact (header_edge _ _ _ _ _ _ HF Left).
Qed.

Lemma restrict_kept : forall bs blocks m bytes,
  incl bs blocks -> keeps_bytes blocks m bytes -> keeps_bytes bs m bytes.
Proof. intros * Inside Kept b I. exact (Kept b (Inside b I)). Qed.

Theorem restrict_stop : forall bs blocks m last,
  incl bs blocks -> preserved_at_stop blocks m last -> preserved_at_stop bs m last.
Proof.
  intros * Inside Kept. destruct last;[exact Kept| | |];exact (restrict_kept _ _ _ _ Inside Kept).
Qed.

Theorem original_backing : forall E M G H cl ca h g bs im m last,
  stacks_resident E M G H cl ca h g bs im ->
  project_stacks E M G H cl ca h g bs m = Some im ->
  preserved_at_stop (stack_blocks im) (stack_words im) last ->
  preserved_at_stop (backing_blocks E cl ca bs im) m last.
Proof.
  intros * Live Built Kept.
  apply (shift_stop _ _ _ _ (projected_edge _ _ _ _ _ _ _ _ _ _ _ Live Built)).
  refine (restrict_stop _ _ _ _ _ Kept). intros b I.
  apply (Permutation_in _ (separate_headers _ _ _ _ _ _ _ _ _ _ Live)).
  exact (or_intror (or_intror I)).
Qed.
