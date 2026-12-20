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
From CppL Require Import NativeKernelContainerExit NativeKernelContainerBoot.
From CppL Require Import NativeKernelContainerAgreement.
Import ListNotations.
Local Open Scope Z_scope.


Definition check_header h :=
  (0 <? h) && (h+32 <=? radix) && (h mod 8 =? 0).

Lemma check_header_exact : forall h, check_header h = true <-> header_fits h.
Proof.
  intro h. unfold check_header,header_fits.
  rewrite !andb_true_iff,Z.ltb_lt,Z.leb_le,Z.eqb_eq,Z.mod_divide by lia. tauto.
Qed.

Definition stack_site h g bs :=
  check_header h && check_header g && scan_blocks (header_region h :: header_region g :: bs).

Theorem stack_site_exact : forall h g bs, stack_site h g bs = true <->
  header_fits h /\ header_fits g /\ disjoint (header_region h :: header_region g :: bs).
Proof.
  intros. unfold stack_site. rewrite !andb_true_iff,!check_header_exact,scan_exact. tauto.
Qed.

(* For each observed operand pair, reserve the original owner blocks
   while placing the two arrays and the new table nodes. The left
   expression must have an empty table for the implemented clone path. *)
Definition container_probe E M G H cl ca :=
  forall low under image V left right x D y
    h g prior m s p q dst N a pc (tls r : bank) offer,
    scan_operands E low under image V left right = Some (([],x),(D,y)) ->
    data_words m -> data_words r -> word (tls 40) ->
    let bs := allocations image ++ prior in
    match stack_site h g bs with
    | false => ~(header_fits h /\ header_fits g /\ disjoint (header_region h :: header_region g :: bs))
    | true =>
      match project_stacks E M G H cl ca h g bs m with
      | None => size_max < stack_bound E h g bs cl ca
      | Some im =>
        stacks_resident E M G H cl ca h g bs im /\
        (forall b, In b (allocations image) -> In b (stack_blocks im)) /\
        match accepted_layout E s im p q dst with
        | false => ~(node_record E /\ disjoint (caller_reserve s (with_stacks im dst) p q))
        | true => checked_boot E M G H cl ca h g bs im s p q dst N a D pc x y tls r offer
          low under image V left right
          (boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y)
        end
      end
    end.

Local Opaque scan_operands boot project_stacks stack_site accepted_layout.

Theorem run_probe : forall E M G H cl ca,
  stack_projection E M G H cl ca -> stack_capacity_result E M G H cl ca ->
  container_probe E M G H cl ca.
Proof.
  intros * Project Capacity low under image V left right x D y h g prior m s p q dst N a pc tls r offer
    Scan W R Guard bs.
  destruct (stack_site h g bs) eqn:Site.
  2: { rewrite <- stack_site_exact,Site. discriminate. }
  destruct (proj1 (stack_site_exact _ _ _) Site) as (L & Hdr & Dsp).
  destruct (project_stacks E M G H cl ca h g bs m) as [im|] eqn:Build.
  - destruct (Project _ _ _ _ _ L Hdr Dsp W Build) as [Live Access]. split;[exact Live|].
    split.
    + destruct (stack_members _ _ _ _ _ _ _ _ _ _ Live) as (_ & _ & Includes & _).
      intros b I. apply Includes. unfold bs. apply in_or_app. now left.
    + destruct (accepted_layout E s im p q dst) eqn:Layout.
      * destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan)
          as [_ [(_ & Fit & Ord & _) _]].
        apply (boot_agreement E M G H cl ca h g bs im s p q dst N a D pc x y tls r offer
          low under image V left right _ Scan).
        exact (boot_decides E M G H cl ca h g bs im s p q dst N a D pc x y tls r offer
          Live Fit Ord R Guard Layout).
      * rewrite <- layout_accepted,Layout. discriminate.
  - apply Z.nle_gt. intros Enough.
    destruct (Capacity h g bs m L Hdr Dsp W Enough) as [im [Hit _]].
    rewrite Build in Hit. discriminate Hit.
Qed.
