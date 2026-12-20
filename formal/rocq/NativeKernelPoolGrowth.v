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
From CppL Require Import NativeKernelTracePressure.
From CppL Require Import NativeKernelScopedPressure.
From CppL Require Import NativeKernelPressureSegments NativeKernelPressureAlarm NativeKernelAlarmPosition.
From CppL Require Import NativeKernelScopedAlarm.
From CppL Require Import NativeKernelPressurePool NativeKernelOwnerStorage NativeKernelImageClearance NativeKernelIdleSlots NativeKernelTicketShape NativeKernelSlotAssignment NativeKernelTicketRemoval NativeKernelPoolExecution NativeKernelPoolFeasibility.
From CppL Require Import NativeKernelScopedAssignment.
From CppL Require Import NativeKernelNodeTrace.
From CppL Require Import NativeKernelNodeNecessity.
From CppL Require Import NativeKernelRepackNodes NativeKernelPoolShortage NativeKernelTicketPressure.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Definition grow pool extra := Slots (occupied pool) (idle pool ++ extra).

Theorem grow_cons : forall pool event action post, assign_slot pool event = Some (action,post) ->
  forall extra, assign_slot (grow pool extra) event = Some (action,grow post extra).
Proof.
  intros pool [id b|id addr] action post Step extra.
  - destruct pool as [used [|c free]];[discriminate|]. injection Step as <- <-. reflexivity.
  - cbn [assign_slot grow occupied idle] in *.
    destruct (take_grant id (occupied pool)) as [[c rest]|];[|discriminate].
    injection Step as <- <-. reflexivity.
Qed.

Theorem grow_trace : forall events pool actions last,
  assign_all pool events = Some (actions,last) ->
  forall extra, assign_all (grow pool extra) events = Some (actions,grow last extra).
Proof.
  induction events as [|e events IH]; intros pool actions last Run extra.
  - injection Run as <- <-. reflexivity.
  - apply assign_cons in Run as (a & mid & rest & -> & Step & End).
    apply assign_cons. exists a,(grow mid extra),rest.
    exact (conj eq_refl (conj (grow_cons _ _ _ _ Step extra) (IH _ _ _ End extra))).
Qed.

Theorem grow_empty : forall events blocks actions last,
  assign_all (empty_pool blocks) events = Some (actions,last) ->
  forall extra, assign_all (empty_pool (blocks ++ extra)) events = Some (actions,grow last extra).
Proof. intros * Run extra. exact (grow_trace _ _ _ _ Run extra). Qed.

Theorem grow_partition : forall blocks pool, pool_partition blocks pool ->
  forall extra, pool_partition (blocks ++ extra) (grow pool extra).
Proof.
  unfold pool_partition. intros * Part extra. cbn [grow idle occupied].
  rewrite app_assoc. now apply Permutation_app_tail.
Qed.

Theorem grow_unused : forall pool extra, pool_keys (grow pool extra) = pool_keys pool /\
  length (idle (grow pool extra)) = length (idle pool) + length extra.
Proof. intros. split;[reflexivity|apply length_app]. Qed.

Theorem placement_head : forall E bs n ps, place_nodes E bs n = Some ps ->
  forall k, k <= n -> place_nodes E bs k = Some (firstn k ps).
Proof.
  intros * Run k Le. pose proof (prefix_search E n bs n (Nat.le_refl n)) as Eq.
  rewrite Run in Eq. destruct (Nat.leb_spec0 n (length (attempted_nodes E bs n)));[|discriminate].
  injection Eq as ->. rewrite (prefix_search E n bs k Le),firstn_firstn,Nat.min_l by lia.
  now rewrite (proj2 (Nat.leb_le k (length (attempted_nodes E bs n))) ltac:(lia)).
Qed.

Theorem search_head : forall E h xs ys ps, search_pool E h (xs ++ ys) = Some ps ->
  search_pool E h xs = Some (firstn (high_water 0 xs) ps).
Proof.
  intros * Full. apply (placement_head _ _ _ _ Full). rewrite water_append. lia.
Qed.

Theorem search_grows : forall E h xs ys ps qs, search_pool E h xs = Some ps ->
  search_pool E h (xs ++ ys) = Some qs -> exists extra, qs = ps ++ extra.
Proof.
  intros * First Next. rewrite (search_head _ _ _ _ _ Next) in First.
  injection First as <-. exists (skipn (high_water 0 xs) qs). now rewrite firstn_skipn.
Qed.
