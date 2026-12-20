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
From CppL Require Import NativeKernelContainerExit.
Import ListNotations.
Local Open Scope Z_scope.


(* Include the memory and lifetime reservations accompanying the two
   scanned operands in the list passed to project_stacks. *)
Definition accepted_layout E s im p q dst :=
  Z.eqb (bytes (node_request E)) 64 && Z.eqb (aligned (node_request E)) 16 &&
  scan_blocks (caller_reserve s (with_stacks im dst) p q).

Theorem layout_accepted : forall E s im p q dst,
  accepted_layout E s im p q dst = true <->
  node_record E /\ disjoint (caller_reserve s (with_stacks im dst) p q).
Proof.
  intros. unfold accepted_layout.
  rewrite !andb_true_iff,!Z.eqb_eq,scan_exact,node_abi_match. reflexivity.
Qed.

Definition table_complete E M G H cl ca h g bs im s p q dst N D pc x y tls r offer t place n :=
  ready_containers E M G H cl ca h g bs im s p q dst tls r place n t pc x y /\
  nodes_in N None t /\ rows t = enc_terms D /\
  exists visits last,
    machine_at s p q dst tls r (screened s q (both_keys h g) offer) t place n = Some (visits,last) /\
    ordered_prefix visits (tree_order place t) /\ NoDup visits /\
    table_outcome s q dst r pc x y place t (protect_offers (both_keys h g) offer) visits last /\
    forall e, last = ConstantStop e ->
      map (read_pair_at n) visits = enc_terms D /\ containers_after E M G H cl ca h g bs im e.

Local Opaque boot guarded_subtraction machine_at.

Theorem run_resident : forall E M G H cl ca h g bs im s p q dst N a D pc x y t place n
  (tls r : bank) offer,
  stacks_resident E M G H cl ca h g bs im -> rows_fit D -> increasing D ->
  data_words r -> word (tls 40) -> accepted_layout E s im p q dst = true ->
  boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y = Started t place n ->
  table_complete E M G H cl ca h g bs im s p q dst N D pc x y tls r offer t place n.
Proof.
  intros * Live F O R Guard Layout Start.
  apply layout_accepted in Layout as [A Dsp].
  destruct (containers_resident E M G H cl ca h g bs im s p q dst N a D pc x y t place n tls r
    Live A F O R Guard Dsp Start) as (L & Hdr & Acc & Input & Fields & Nodes & Rows).
  split;[exact (conj L (conj Hdr (conj Acc (conj Input Fields))))|].
  split;[exact Nodes|]. split;[exact Rows|].
  pose proof (proj1 (proj2 (proj2 (proj2 (proj1 Live))))) as W.
  destruct (started_machine E s _ p q dst N a D _ pc x y t place n tls r
    (screened s q (both_keys h g) offer) (proj1 (node_abi_match _) A) F O W R Guard Start)
    as (visits & last & Run & _ & _ & Terms).
  destruct (table_outcome_exact s p q dst tls n r place t pc x y
    (protect_offers (both_keys h g) offer) visits last Input Run) as [Prefix [Unique End]].
  exists visits,last. split;[exact Run|]. split;[exact Prefix|]. split;[exact Unique|].
  split;[exact End|]. intros e ->. split.
  - rewrite (proj1 End). exact Terms.
  - exact (built_containers_after E M G H cl ca h g bs im s p q dst N a D pc x y t place n
      tls r offer visits e Live A F O R Guard Dsp Start Run).
Qed.

Definition boot_outcome E M G H cl ca h g bs im s p q dst N a D pc x y tls r offer status :=
  match status with
  | SiteRejected => valid_setup s p q dst pc x y = false \/ ~separated p q
  | TableRejected => valid_setup s p q dst pc x y = true /\ separated p q /\ read_table N a D = None
  | StorageExhausted => valid_setup s p q dst pc x y = true /\ separated p q /\
      exists t, read_table N a D = Some t /\
        ~ exists ps, length ps = length (cells t) /\ physical E (caller_reserve s (with_stacks im dst) p q) ps
  | Started t place n => table_complete E M G H cl ca h g bs im s p q dst N D pc x y tls r offer t place n
  end.

Theorem exhausted_request : forall E s bs p q dst N a D m pc x y,
  disjoint (caller_reserve s bs p q) ->
  boot E s bs p q dst N a D m pc x y = StorageExhausted ->
  valid_setup s p q dst pc x y = true /\ separated p q /\
    exists t, read_table N a D = Some t /\
      ~ exists ps, length ps = length (cells t) /\ physical E (caller_reserve s bs p q) ps.
Proof.
  intros * Disjoint Run. destruct (valid_setup s p q dst pc x y) eqn:Site.
  2: { pose proof (proj2 (boot_rejected E s bs p q dst N a D m pc x y) (or_introl Site)) as Bad.
       rewrite Run in Bad. discriminate Bad. }
  destruct (separate_inputs p q) eqn:Apart.
  2: { assert (Ne : ~separated p q) by (rewrite <- separate_inputs_spec,Apart;discriminate).
       pose proof (proj2 (boot_rejected E s bs p q dst N a D m pc x y) (or_intror Ne)) as Bad.
       rewrite Run in Bad. discriminate Bad. }
  apply separate_inputs_spec in Apart. split;[reflexivity|]. split;[exact Apart|].
  destruct (read_table N a D) as [t|] eqn:Read.
  - exists t. exact (conj eq_refl (proj1 (boot_no_space E s bs p q dst N a D m pc x y t
      Site Apart Read Disjoint) Run)).
  - pose proof (proj2 (boot_table_invalid E s bs p q dst N a D m pc x y)
      (conj Site (conj Apart Read))) as Bad. rewrite Run in Bad. discriminate Bad.
Qed.

Theorem boot_decides : forall E M G H cl ca h g bs im s p q dst N a D pc x y (tls r : bank) offer,
  stacks_resident E M G H cl ca h g bs im -> rows_fit D -> increasing D ->
  data_words r -> word (tls 40) -> accepted_layout E s im p q dst = true ->
  boot_outcome E M G H cl ca h g bs im s p q dst N a D pc x y tls r offer
    (boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y).
Proof.
  intros * Live F O R Guard Layout.
  destruct (boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y) eqn:Start.
  - exact (proj1 (boot_rejected _ _ _ _ _ _ _ _ _ _ _ _ _) Start).
  - exact (proj1 (boot_table_invalid _ _ _ _ _ _ _ _ _ _ _ _ _) Start).
  - exact (exhausted_request _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 (proj1 (layout_accepted _ _ _ _ _ _) Layout)) Start).
  - exact (run_resident E M G H cl ca h g bs im s p q dst N a D pc x y _ _ _ tls r offer
      Live F O R Guard Layout Start).
Qed.
