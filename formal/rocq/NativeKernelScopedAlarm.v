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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Lemma scoped_grant_at : forall h p id b q last local,
  scoped_run h (p ++ GrantBlock id b :: q) last local ->
  exists mid held after, scoped_run h p mid held /\
    arena_step mid (GrantBlock id b) = Some after /\
    replay_events after q = Some last /\
    scoped_run h (p ++ [GrantBlock id b]) after ((id,b)::held).
Proof.
  intros * Run.
  destruct (scoped_prefix _ _ _ _ Run p (GrantBlock id b :: q) eq_refl)
    as (mid & held & Part & _).
  destruct Run as [OK [Replay _]]. pose proof (proj1 (proj2 Part)) as Before.
  rewrite replay_append,Before in Replay. cbn [replay_events] in Replay.
  destruct (arena_step mid (GrantBlock id b)) as [after|] eqn:Step;try discriminate.
  exists mid,held,after. split;[assumption|]. split;[exact Step|]. split;[assumption|].
  split;[assumption|]. split.
  - rewrite replay_append,Before. cbn [replay_events]. now rewrite Step.
  - exact (owns_grant _ _ _ _ _ _ (proj2 (proj2 Part)) Step).
Qed.

Theorem scoped_alarm : forall h events last local, scoped_run h events last local ->
  forall limit k, alarm limit 0 events = Some k ->
  exists p q id b mid held after,
    events = p ++ GrantBlock id b :: q /\ k = S (length p) /\
    scoped_run h p mid held /\ peak_limit h p limit /\ length held = limit /\
    id = serial h + grant_count p /\
    room_between b (inventory mid) = true /\
    arena_step mid (GrantBlock id b) = Some after /\
    replay_events after q = Some last /\
    scoped_run h (p ++ [GrantBlock id b]) after ((id,b)::held).
Proof.
  intros * Run limit k Hit.
  destruct (proj1 (alarm_site _ _ _) Hit) as (p & q & id & b & Eq & Size & Bound & Full).
  subst events.
  destruct (scoped_grant_at _ _ _ _ _ _ _ Run) as (mid & held & after & Part & Step & End & Post).
  destruct (proj1 (permit_block _ _ _ _) Step) as (Id & Room & _).
  exists p,q,id,b,mid,held,after. split;[reflexivity|]. split;[assumption|].
  split;[assumption|]. split;[now apply (proj2 (peak_exact _ _ _ _ Part _))|].
  split;[now rewrite <- (scoped_load _ _ _ _ Part)|].
  split;[rewrite Id;exact (serial_exact _ _ _ (proj1 (proj2 Part)))|].
  auto.
Qed.

Theorem scoped_clear : forall h events last local, scoped_run h events last local ->
  forall limit, alarm limit 0 events = None <-> peak_limit h events limit.
Proof. intros * Run limit. now rewrite alarm_clear,(peak_exact _ _ _ _ Run). Qed.

Theorem disposal_alarm : forall events order limit n,
  alarm limit n (events ++ relinquish order) = alarm limit n events.
Proof.
  intros. destruct (alarm limit n events) as [k|] eqn:Hit.
  - now apply alarm_before.
  - rewrite alarm_clear,disposal_peak. now apply alarm_clear.
Qed.

Theorem second_alarm : forall h events mid, scoped_run h events mid [] ->
  forall limit, peak_limit h events limit ->
  forall rest, alarm limit 0 (events ++ rest) =
    option_map (Nat.add (length events)) (alarm limit 0 rest).
Proof.
  intros * Run limit Small rest.
  now rewrite (alarm_after _ _ _ (proj2 (scoped_clear _ _ _ _ Run _) Small)),
    (closed_load _ _ _ Run).
Qed.
