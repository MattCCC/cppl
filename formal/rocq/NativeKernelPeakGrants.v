From Stdlib Require Import String List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelInterface NativeKernelSubtractExits NativeKernelSubtractDiagnostic NativeKernelSubtractReporting NativeKernelSubtractAgreement
  NativeKernelOrderedTableCopy NativeKernelSubtractCopy.
From CppL Require Import NativeKernelSubtractResources NativeKernelSubtractOutcome.
From CppL Require Import NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes.
From CppL Require Import NativeKernelAutomaticSubtract NativeKernelImagePacking NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationRetirement NativeKernelAllocationLog NativeKernelAllocationFrame NativeKernelNodeReservations NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelGrantPrefix NativeKernelCellTickets.
From CppL Require Import NativeKernelTableInventory NativeKernelCellGrants NativeKernelAllocationCoverage.
From CppL Require Import NativeKernelCloneInventory NativeKernelNodeAttempts NativeKernelAllocationPacking NativeKernelAllocationSnapshot NativeKernelAllocationImage NativeKernelAllocationReconcile NativeKernelImageNodes NativeKernelImageStorage NativeKernelExpressionImage NativeKernelImageSubtract NativeKernelNodeRetry.
From CppL Require Import NativeKernelCloneLog.
From CppL Require Import NativeKernelTicketDelta NativeKernelEntryHistory NativeKernelTableLedger NativeKernelPaidTraversal NativeKernelPaidLoop NativeKernelPaidReport NativeKernelLoggedClone.
From CppL Require Import NativeKernelPaidCopy NativeKernelEventCosts NativeKernelIssuedGrants.
From CppL Require Import NativeKernelScopedRecovery.
From CppL Require Import NativeKernelDeliveryLedger.
From CppL Require Import NativeKernelDeliveryBounds NativeKernelPlacedSubtract.
From CppL Require Import NativeKernelCallerAccount.
From CppL Require Import NativeKernelAccountedEnd.
From CppL Require Import NativeKernelSubtractAccount NativeKernelTrialCharges NativeKernelRefusedTrial.
From CppL Require Import NativeKernelNestedDonor NativeKernelSubtractComparison NativeKernelImageExecution NativeKernelArgumentImage NativeKernelBorrowedWindow NativeKernelNestedCheck NativeKernelNestedReplay NativeKernelSubtractionInputs NativeKernelCallerLifetime NativeKernelExpressionExit NativeKernelTablePairRead NativeKernelProtectedGrants NativeKernelNestedProtection NativeKernelNodeCapacity NativeKernelSubtractDecision NativeKernelGuardedReplay NativeKernelDenialRecovery NativeKernelObservedLedger NativeKernelGrantSections NativeKernelOwnerTickets NativeKernelBorrowedTickets NativeKernelObservedSections NativeKernelStackOwners NativeKernelExpressionRead NativeKernelStackOperands.
From CppL Require Import NativeKernelObservationReplay NativeKernelObservedReservations NativeKernelScopedReservations NativeKernelNestedAccount NativeKernelSectionAliases NativeKernelNestedHistory NativeKernelReplayHistory.
From CppL Require Import NativeKernelWitnessedRuns.
From CppL Require Import NativeKernelWitnessedCopy NativeKernelMemoryEntry NativeKernelScannedSubtraction.
From CppL Require Import NativeKernelObservedExecution.
From CppL Require Import NativeKernelObservedAttempt NativeKernelCloneSchedule NativeKernelClockOrder NativeKernelCloneCalls NativeKernelCloneClocks NativeKernelMeasuredClone NativeKernelMeasuredCopy NativeKernelCloneLimit NativeKernelCloneSlots NativeKernelSourceRefusal NativeKernelPlannedCopy NativeKernelPredictCopy NativeKernelPredictedTermination NativeKernelPredictedRelease.
From CppL Require Import NativeKernelObservedConstructor.
From CppL Require Import NativeKernelLoopReceipt.
From CppL Require Import NativeKernelCopyReceipt.
From CppL Require Import NativeKernelSettledCall.
From CppL Require Import NativeKernelPeakLimit.
From CppL Require Import NativeKernelRowFault NativeKernelFaultPersistence NativeKernelFirstFault NativeKernelFaultDecision NativeKernelPredictDiagnostic NativeKernelSubtractDiagnosticSpec NativeKernelSourceDiagnosis.
From CppL Require Import NativeKernelObservedDiagnosis.
From CppL Require Import NativeKernelPredictedPhase.
From CppL Require Import NativeKernelRejectedWalk.
From CppL Require Import NativeKernelErrorReceipt.
From CppL Require Import NativeKernelErrorDelivery.
From CppL Require Import NativeKernelErrorCopy NativeKernelErrorResults.
From CppL Require Import NativeKernelArithmeticReplay NativeKernelCopyRetries NativeKernelObservedRecovery.
From CppL Require Import NativeKernelArithmeticScope NativeKernelDiagnosedAttempts.
From CppL Require Import NativeKernelReplayAttempts.
From CppL Require Import NativeKernelReplayCut.
From CppL Require Import NativeKernelReplayComplete NativeKernelReplayCharges.
From CppL Require Import NativeKernelReplayBoundaries NativeKernelReplayObservations NativeKernelAttemptUniqueness.
From CppL Require Import NativeKernelSourcePrediction NativeKernelSourceTransfer NativeKernelCapacityProbe NativeKernelCapacityMatch NativeKernelServicePartition NativeKernelOriginalGrants NativeKernelServiceLayout NativeKernelMissingPosition NativeKernelRecordedSource.
From CppL Require Import NativeKernelReplayOpening.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition peak_grants E t clocks :=
  fold_right Nat.max 0 (map (fun n => allocations_before_exit E n t) clocks).

Definition schedule_fits E h t clocks := Nat.leb (peak_grants E t clocks) (clone_slots E h t).

Theorem peak_iff : forall E t clocks limit,
  peak_grants E t clocks <= limit <->
    Forall (fun n => allocations_before_exit E n t <= limit) clocks.
Proof.
  intros E t clocks. induction clocks as [|n clocks IH];intros limit.
  - split;[constructor|cbn;lia].
  - change (Nat.max (allocations_before_exit E n t) (peak_grants E t clocks) <= limit <->
      Forall (fun k => allocations_before_exit E k t <= limit) (n::clocks)).
    rewrite Nat.max_lub_iff,IH,Forall_cons_iff. reflexivity.
Qed.

Theorem peak_ceiling : forall E t clocks, peak_grants E t clocks <= length (cells t).
Proof.
  intros. apply peak_iff,Forall_forall. intros k _. apply original_limit.
Qed.

Theorem schedule_space : forall E h t clocks,
  schedule_fits E h t clocks = true <->
  space_for E (inventory h) (peak_grants E t clocks).
Proof.
  intros. unfold schedule_fits. rewrite Nat.leb_le,slots_iff by apply peak_ceiling.
  split.
  - intros (ps & Plan). destruct (place_nodes_sound _ _ _ _ Plan) as [Size Place].
    rewrite <- Size. exact (placed_capacity _ _ _ Place).
  - apply place_nodes_complete.
Qed.

Theorem schedule_service : forall E h t clocks,
  schedule_fits E h t clocks = true <->
    Forall (fun n => same_decision E h n t) clocks.
Proof.
  intros. unfold schedule_fits. rewrite Nat.leb_le,peak_iff.
  split;intros All;rewrite Forall_forall in *;intros n At.
  - exact (proj2 (service_charge_iff E h n t) (All n At)).
  - exact (proj1 (service_charge_iff E h n t) (All n At)).
Qed.

Theorem schedule_missing : forall E h t clocks,
  schedule_fits E h t clocks = false <->
  exists n j, In n clocks /\ nth_error (clone_schedule t (S n)) (clone_slots E h t) = Some j /\
    predict_copy E h n t = CopyStops (clone_slots E h t) j AllocationFailure /\
    serves_node E j = None.
Proof.
  intros E h t clocks. split.
  - intros Short. unfold schedule_fits in Short. apply Nat.leb_gt in Short.
    assert (Hit : exists n, In n clocks /\ clone_slots E h t < allocations_before_exit E n t).
    { induction clocks as [|n clocks IH];[cbn in Short;lia|].
      change (clone_slots E h t < Nat.max (allocations_before_exit E n t)
        (peak_grants E t clocks)) in Short.
      destruct (Nat.lt_ge_cases (clone_slots E h t) (allocations_before_exit E n t)) as [Yes|No].
      - exists n. split;[now left|exact Yes].
      - destruct (IH ltac:(lia)) as (k & Member & Limit).
        exists k. split;[now right|exact Limit]. }
    destruct Hit as (n & Member & Over).
    destruct (missing_position _ _ _ _ (proj2 (service_overflow_iff E h n t) Over))
      as (j & Tick & Granted & _ & Price & _).
    exists n,j. exact (conj Member (conj Tick (conj Price Granted))).
  - intros (n & j & Member & Tick & Price & Granted).
    destruct (schedule_fits E h t clocks) eqn:All;[|reflexivity].
    apply schedule_service in All. rewrite Forall_forall in All.
    specialize (All n Member). unfold same_decision in All. rewrite All in Price.
    destruct (first_source_refusal _ _ _ _ _ _ Price) as (_ & Refused & _).
    congruence.
Qed.
