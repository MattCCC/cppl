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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition opens_with E initial t ps events :=
  exists heap tail, replay_events initial (clone_grants E (serial initial) t ps) = Some heap /\
    events = clone_grants E (serial initial) t ps ++ tail.

Lemma delivered_prefix : forall E initial opens heap reserve u tag f t steps a c b d h pre view how s w trace final local,
  delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view how s w trace final local ->
  exists rest, trace = opens ++ rest.
Proof.
  intros * (changes & full & code & loc & last & g & _ & _ & _ & _ & Eq & _).
  eexists. exact Eq.
Qed.

Theorem successful_opening : forall E initial reserve sc env n f b d h u V m R D x y t s ps
    payload trace final local,
  copy_receipt E initial reserve sc env n f b d h u V m R D x y t s ps payload
    trace final local -> forall order,
  opens_with E initial t ps (trace ++ relinquish order).
Proof.
  intros * (heap & Copy & _ & _ & _ & _ & Receipt) order.
  destruct (receipt_delivery E initial (clone_grants E (serial initial) t ps) heap reserve
      (number_cells (serial initial) (preorder t)) (clone_locations E n f t ps) t sc env
      (next s) m b d h u _ _ _ _ R D x y payload trace final local Receipt)
    as (steps & F & pre & view & p & q & how & _ & _ & Log & _).
  destruct (delivered_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Log) as (tail & Eq).
  exists heap,(tail ++ relinquish order). split;[exact Copy|]. now rewrite Eq,app_assoc.
Qed.

Theorem diagnostic_opening : forall E initial reserve sc env n f b d h u V m R D x y t s ps site trace final,
  error_copy E initial reserve sc env n f b d h u V m R D x y t s ps site trace final -> opens_with E initial t ps trace.
Proof.
  intros * (heap & Copy & _ & _ & _ & _ & Receipt).
  destruct (error_delivery E initial (clone_grants E (serial initial) t ps) heap reserve
      (number_cells (serial initial) (preorder t)) (clone_locations E n f t ps) t sc env
      (next s) m b d h u _ _ _ _ R D x y site trace final Receipt)
    as (steps & F & pre & view & p & q & how & _ & _ & Log & _).
  destruct (delivered_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Log) as (tail & Eq).
  exists heap,tail. exact (conj Copy Eq).
Qed.

Theorem opening_records : forall E h n t R t' ps events,
  source_prediction E n t = CopyFits -> rows t = enc_terms R -> rows t' = enc_terms R ->
  NoDup (preorder t') -> place_nodes E (inventory h) (length R) = Some ps ->
  physical E (inventory h) ps -> opens_with E h t' ps events ->
  exists positions full tail, records_grants E h n t positions full /\
    Permutation ps positions /\ events = grant_nodes E (serial h) positions ++ tail.
Proof.
  intros * Ready Left Right Unique Plan Safe (full & tail & Log & Eq).
  pose proof (proj1 (place_nodes_sound _ _ _ _ Plan)) as Size.
  rewrite <- (copied_count _ _ Right) in Plan.
  pose proof (chosen_addresses _ _ _ _ Unique Plan) as Order.
  exists (map (addresses (cells t') ps) (preorder t')),full,tail.
  split;[|exact (conj Order Eq)]. split.
  - unfold allocations_before_exit. rewrite Ready. cbn [charge_of].
    rewrite <- (Permutation_length Order),Size. symmetry. exact (copied_count _ _ Left).
  - exact (conj (proj2 (reorder_physical _ _ _ _ Order Safe)) Log).
Qed.
