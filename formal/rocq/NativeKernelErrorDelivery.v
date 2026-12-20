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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

#[local] Opaque source_loop checker_loop reported release_terms free_cell exit_policy term_pair
  enc_expression subtract_rows charge explains_refusal.

Theorem error_delivery : forall E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final,
  error_receipt E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final ->
  exists steps F pre view s w why,
    Forall (routed F) steps /\ length steps <= length D /\
    delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view why s w trace final [] /\
    (why = Overflow \/ exists e, why = Failed e /\
       S (serial final) = serial heap + total_charge row_attempt steps).
Proof.
  intros * (steps & F & pre & view & s & w & how & Route & _ & Walk & Mode).
  pose proof (proj1 (walk_limit _ _ _ _ _ _ _ _ _ _ _ _ _ Walk)) as Size.
  destruct Mode as [(_ & _ & _ & _ & _ & _ & Log)|(e & Eq & _ & _ & _ & Log)].
  - exists steps,F,pre,view,s,w,Overflow. exact (conj Route (conj Size (conj Log (or_introl eq_refl)))).
  - subst how. exists steps,F,pre,view,s,w,(Failed e).
    split;[exact Route|]. split;[exact Size|]. split;[exact Log|]. right.
    exists e. split;[reflexivity|].
    exact (denial_clock _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Log Walk).
Qed.

Theorem error_scope : forall E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final,
  error_receipt E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final ->
  arena_ok initial -> replay_events initial opens = Some heap ->
  scoped_run initial trace final [].
Proof.
  intros * Receipt Ok Copy.
  destruct (error_delivery E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final Receipt)
    as (steps & F & pre & view & s & w & why & _ & _ & Log & _).
  exact (delivered_run E initial opens heap reserve u tag f t steps a c b d h pre view why s w trace final [] Ok Copy Log).
Qed.

Theorem error_cost : forall E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final,
  error_receipt E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final ->
  serial heap <= serial final <= serial heap + length D /\
  exists steps F, Forall (routed F) steps /\ length steps <= length D /\
    serial final = serial heap + total_charge (row_charge F) steps.
Proof.
  intros * Receipt.
  destruct (error_delivery E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final Receipt)
    as (steps & F & pre & view & s & w & how & Routes & Bound & Log & _).
  pose proof (delivery_clock E initial opens heap reserve u tag f t steps a c b d h pre view how s w trace final [] F Log Routes) as Count.
  split.
  - destruct Log as (changes & full & code & loc & last & g & Trail & _).
    pose proof (proj1 (proj2 (trail_balance _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail))) as Budget.
    rewrite (charge_replay _ _ Routes),(trail_charges _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail) in Count.
    lia.
  - exists steps,F. exact (conj Routes (conj Bound Count)).
Qed.
