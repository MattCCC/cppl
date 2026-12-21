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
Import ListNotations.
Local Open Scope Z_scope.


(* Memory and TLS use byte addresses. Register i occupies eight bytes
   starting at offset 8*i in the register image. *)
Definition octet_image := Z -> { z : Z | byte_value z }.
Definition as_bytes (image : octet_image) : bank := fun p => proj1_sig (image p).
Definition as_words image := pack (as_bytes image).
Definition register_file image : bank := fun i => as_words image (8*i).

Lemma valid_octets : forall image, byte_memory (as_bytes image).
Proof. intros image p. exact (proj2_sig (image p)). Qed.

Lemma valid_words : forall image, data_words (as_words image).
Proof. intros. exact (pack_words _ (valid_octets image)). Qed.

Lemma valid_registers : forall image, data_words (register_file image).
Proof. intros image i. exact (valid_words image (8*i)). Qed.

Lemma original_image : forall image a, view (as_words image) a = as_bytes image a.
Proof. intros. exact (original_byte _ _ (valid_octets image)). Qed.

Definition scan_delivery E M G H cl ca low under image V left right
    h g prior raw s p q dst N a pc thread registers offer log actions :=
  let bs := allocations image ++ prior in
  if stack_site h g bs then
    match scan_operands E low under image V left right with
    | Some (([],x),(D,y)) =>
      match project_stacks E M G H cl ca h g bs (as_words raw) with
      | Some im =>
        if accepted_layout E s im p q dst then
          match boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y with
          | Started t place n =>
            match machine_at s p q dst (as_words thread) (register_file registers)
              (screened s q (both_keys h g) (checked_regions (stack_blocks im) offer)) t place n with
            | Some (_,last) =>
              if follows_rows E (live_during E s p q dst im place t) D actions then
                read_delivery E s p q dst im place t log actions D last
              else None
            | None => None
            end
          | _ => None
          end
        else None
      | None => None
      end
    | _ => None
    end
  else None.

Definition delivery_probe E M G H cl ca :=
  forall low under image V left right h g prior raw s p q dst N a pc thread registers offer log actions result,
    scan_delivery E M G H cl ca low under image V left right h g prior raw s p q dst N a pc
      thread registers offer log actions = Some result ->
    let bs := allocations image ++ prior in
    exists x D y im t place n,
      scan_operands E low under image V left right = Some (([],x),(D,y)) /\
      project_stacks E M G H cl ca h g bs (as_words raw) = Some im /\
      boot E s (with_stacks im dst) p q dst N a D (stack_words im) pc x y = Started t place n /\
      accounted_steps E (live_during E s p q dst im place t) D log actions /\
      verified_return E M G H cl ca h g bs im s p q dst N D pc x y
        (as_words thread) (register_file registers) offer low under image V left right
        t place n log actions (as_words raw) result.

Lemma delivered_steps : forall E s p q dst im place t log actions D last result,
  follows_rows E (live_during E s p q dst im place t) D actions = true ->
  read_delivery E s p q dst im place t log actions D last = Some result ->
  accounted_steps E (live_during E s p q dst im place t) D log actions.
Proof.
  intros * Events Read.
  destruct last as [| | |[|ip out [|target final]]];try discriminate Read.
  cbn [read_delivery] in Read. unfold read_result in Read.
  destruct (output_scope log actions) as [[[initial after] own]|] eqn:Scope;[|discriminate].
  destruct (_ && _)%bool eqn:Test;[|discriminate].
  apply Bool.andb_true_iff in Test as [_ Space]. apply output_space_exact in Space as [_ [B _]].
  exact (checked_steps _ _ _ _ _ _ _ _ Scope B Events).
Qed.

Local Opaque stack_site project_stacks accepted_layout boot machine_at read_delivery scan_operands.

Theorem delivery_from_bytes : forall E M G H cl ca,
  byte_probe E M G H cl ca -> delivery_probe E M G H cl ca.
Proof.
  intros * [_ Probe] low under image V left right h g prior raw s p q dst N a pc thread registers
    offer log actions result Read bs.
  unfold scan_delivery in Read. cbv zeta in Read. fold bs in Read.
  destruct (stack_site h g bs) eqn:Site;[|discriminate Read].
  destruct (scan_operands E low under image V left right)
    as [[[[|row rows] x] [D y]]|] eqn:Scan;try discriminate Read.
  destruct (project_stacks _ _ _ _ _ _ _ _ _ _) as [im|] eqn:Built;[|discriminate Read].
  destruct (accepted_layout _ _ _ _ _ _) eqn:Layout;[|discriminate Read].
  destruct (boot _ _ _ _ _ _ _ _ _ _ _ _ _) as [| | |t place n] eqn:Start;try discriminate Read.
  destruct (machine_at _ _ _ _ _ _ _ _ _ _) as [[visits last]|] eqn:Run;[|discriminate Read].
  destruct (follows_rows E (live_during E s p q dst im place t) D actions)
    eqn:Events;[|discriminate Read].
  destruct (Probe low under image V left right x D y h g prior (as_words raw) s p q dst N a pc
    (as_words thread) (register_file registers) offer im t place n Scan (valid_words raw)
    (valid_registers registers) (valid_words thread 40) Site Built Layout Start) as [Replay Safe].
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan) as [_ [(_ & _ & Sort & _) _]].
  exists x,D,y,im,t,place,n. split;[first [exact Scan|reflexivity]|]. split;[first [exact Built|reflexivity]|]. split;[exact Start|].
  split;[exact (delivered_steps _ _ _ _ _ _ _ _ _ _ _ _ _ Events Read)|].
  exact (returned_region E M G H cl ca h g bs im s p q dst N D pc x y
    (as_words thread) (register_file registers) offer low under image V left right
    t place n log actions (as_words raw) result visits last Sort Replay Run (Safe _ _ Run) Read).
Qed.
