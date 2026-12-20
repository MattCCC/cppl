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
From CppL Require Import NativeKernelSourcePrefix NativeKernelPeakGrants.
From CppL Require Import NativeKernelSourcePrefixes.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Fixpoint first_short E h t (clocks : list nat) : option (nat * nat) :=
  match clocks with
  | [] => None
  | k::rest =>
      if Nat.leb (allocations_before_exit E k t) (clone_slots E h t)
      then option_map (fun item => (S (fst item),snd item)) (first_short E h t rest)
      else Some (0,k)
  end.

Theorem short_none : forall E h t clocks,
  first_short E h t clocks = None <-> schedule_fits E h t clocks = true.
Proof.
  intros E h t clocks. induction clocks as [|k rest IH].
  - split;reflexivity.
  - rewrite (schedule_cons E h h t k rest eq_refl),<- IH,service_charge_iff.
    cbn [first_short]. destruct (Nat.leb_spec0 (allocations_before_exit E k t) (clone_slots E h t));
      destruct (first_short E h t rest);cbn [option_map];intuition (try congruence;lia).
Qed.

Theorem short_some : forall E h t clocks i k,
  first_short E h t clocks = Some (i,k) <->
  nth_error clocks i = Some k /\ schedule_fits E h t (firstn i clocks) = true /\
    ~ same_decision E h k t.
Proof.
  intros E h t clocks. induction clocks as [|n rest IH];intros [|i] k.
  - split;[discriminate|intros [Bad _];discriminate].
  - split;[discriminate|intros [Bad _];discriminate].
  - cbn [first_short firstn nth_error].
    destruct (Nat.leb_spec0 (allocations_before_exit E n t) (clone_slots E h t)) as [Enough|Short].
    + split.
      * destruct (first_short E h t rest) as [[p j]|];discriminate.
      * intros [Eq [_ Bad]]. injection Eq as <-. exact (False_rect _
          (Bad (proj2 (service_charge_iff _ _ _ _) Enough))).
    + split.
      * intros Eq. injection Eq as <-. split;[reflexivity|]. split;[reflexivity|].
        exact (proj2 (service_overflow_iff E h n t) ltac:(lia)).
      * intros [Eq _]. now injection Eq as <-.
  - cbn [first_short firstn nth_error].
    rewrite (schedule_cons E h h t n (firstn i rest) eq_refl),service_charge_iff.
    destruct (Nat.leb_spec0 (allocations_before_exit E n t) (clone_slots E h t)) as [Enough|Short].
    + split.
      * destruct (first_short E h t rest) as [[p j]|] eqn:Found;[|discriminate].
        cbn [option_map fst snd]. intros Eq. injection Eq as -> ->.
        destruct (proj1 (IH i k) eq_refl) as (Hit & Good & Bad).
        exact (conj Hit (conj (conj Enough Good) Bad)).
      * intros (Hit & [_ Good] & Bad).
        rewrite (proj2 (IH i k) (conj Hit (conj Good Bad))). reflexivity.
    + split;[discriminate|intros (_ & [Enough _] & _);lia].
Qed.

Theorem first_short_exact : forall E h t clocks i k,
  first_short E h t clocks = Some (i,k) ->
  exists j, nth_error clocks i = Some k /\ schedule_fits E h t (firstn i clocks) = true /\
    nth_error (clone_schedule t (S k)) (clone_slots E h t) = Some j /\
    serves_node E j = None /\ serves_node (copy_service E h k t) j = Some AllocationFailure /\
    predict_copy E h k t = CopyStops (clone_slots E h t) j AllocationFailure.
Proof.
  intros * Found. apply short_some in Found as (Hit & Ready & Bad).
  destruct (missing_position _ _ _ _ Bad) as (j & At & Grant & Deny & Price & _).
  exists j. exact (conj Hit (conj Ready (conj At (conj Grant (conj Deny Price))))).
Qed.
