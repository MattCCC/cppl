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
From CppL Require Import NativeKernelRepackNodes NativeKernelPoolShortage.
From CppL Require Import NativeKernelCanonicalNodes NativeKernelTicketPressure.
From CppL Require Import NativeKernelPressureDiagnosis NativeKernelOpenInventory NativeKernelPoolGrowth.
From CppL Require Import NativeKernelNodeRows.
From CppL Require Import NativeKernelSettledNodes NativeKernelRepackPrefix.
From CppL Require Import NativeKernelBatchPressure.
From CppL Require Import NativeKernelBatchAssignment NativeKernelRepackLifetimes.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem occupancy_reached : forall events blocks actions pool,
  assign_all (empty_pool blocks) events = Some (actions,pool) ->
  exists p q before after mid, events = p ++ q /\ actions = before ++ after /\
    assign_all (empty_pool blocks) p = Some (before,mid) /\
    assign_all mid q = Some (after,pool) /\
    length (occupied mid) = high_water 0 events /\ pool_partition blocks mid.
Proof.
  intros * Run. destruct (water_reached events 0) as (p & q & Split & Peak).
  rewrite Split in Run. destruct (assign_cut _ _ _ _ _ Run) as (before & after & mid & Cut & A & B).
  exists p,q,before,after,mid. split;[assumption|]. split;[assumption|].
  split;[assumption|]. split;[assumption|]. split.
  - rewrite (proj2 (assign_trace _ _ _ _ A)). exact Peak.
  - exact (proj1 (assign_bound _ _ _ (initially_idle blocks) _ _ A)).
Qed.

Theorem no_idle_slots : forall blocks pool, pool_partition blocks pool ->
  length (occupied pool) = length blocks ->
  idle pool = [] /\ Permutation (map snd (occupied pool)) blocks.
Proof.
  intros * Part Size. pose proof (pool_total _ _ Part) as Total.
  assert (Empty : idle pool = []) by (apply length_zero_iff_nil;lia).
  split;[assumption|]. unfold pool_partition in Part. now rewrite Empty,app_nil_r in Part.
Qed.

Theorem pool_saturated : forall h events last local, scoped_run h events last local ->
  forall E ps actions pool, search_pool E h events = Some ps ->
  assign_all (empty_pool (map (node_at E) ps)) events = Some (actions,pool) ->
  exists p q before after mid, events = p ++ q /\ actions = before ++ after /\
    assign_all (empty_pool (map (node_at E) ps)) p = Some (before,mid) /\
    assign_all mid q = Some (after,pool) /\
    idle mid = [] /\ Permutation (map snd (occupied mid)) (map (node_at E) ps) /\
    scoped_run h before (repacked h p mid) (occupied mid).
Proof.
  intros * Run E ps actions pool Plan Hit.
  destruct (pool_ok _ _ _ _ (proj1 Run) Plan) as (Size & Safe & _).
  destruct (occupancy_reached _ _ _ _ Hit) as (p & q & before & after & mid & Split & Cut &
    A & B & Count & Part).
  destruct (scoped_prefix _ _ _ _ Run _ _ Split) as (earlier & held & Scoped & _).
  assert (Full : length (occupied mid) = length (map (node_at E) ps))
    by now rewrite Count,length_map,Size.
  destruct (no_idle_slots _ _ Part Full) as (Empty & Perm).
  exists p,q,before,after,mid.
  exact (conj Split (conj Cut (conj A (conj B (conj Empty (conj Perm
    (scoped_assignment_run _ _ _ _ Scoped _ _ _ Safe A))))))).
Qed.

Theorem all_slots_issued : forall h events last local, scoped_run h events last local ->
  forall E ps actions pool, search_pool E h events = Some ps ->
  assign_all (empty_pool (map (node_at E) ps)) events = Some (actions,pool) ->
  forall p, In p ps -> exists id, In (GrantBlock id (node_at E p)) actions.
Proof.
  intros * Run E ps actions pool Plan Hit p Inside.
  destruct (pool_saturated _ _ _ _ Run _ _ _ _ Plan Hit) as
    (start & rest & before & after & mid & _ & Cut & _ & _ & _ & Perm & Scoped).
  pose proof (Permutation_in _ (Permutation_sym Perm) (in_map (node_at E) _ p Inside)) as Used.
  apply in_map_iff in Used as ([id b] & Eq & Member). cbn [snd] in Eq. subst b.
  exists id. rewrite Cut. apply in_or_app. left.
  exact (scoped_member _ _ _ _ Scoped _ _ Member).
Qed.

Theorem assigned_from_pool : forall events pool blocks actions last, pool_partition blocks pool ->
  assign_all pool events = Some (actions,last) ->
  forall id b, In (GrantBlock id b) actions -> In b blocks.
Proof.
  induction events as [|e events IH]; intros pool blocks actions last Part Hit id b Member.
  - injection Hit as <- <-. contradiction.
  - apply assign_cons in Hit as (a & mid & rest & -> & Step & End).
    destruct Member as [Eq|Tail].
    + subst a. destruct e as [key orig|key addr];cbn [assign_slot] in Step.
      * destruct (idle pool) as [|c free] eqn:Free;[discriminate|].
        injection Step as Eq1 Eq2 Eq3. subst c. eapply Permutation_in;[exact Part|].
        apply in_or_app. right. rewrite Free. now left.
      * destruct (take_grant key (occupied pool)) as [[x xs]|];discriminate.
    + exact (IH _ _ _ _ (assigned_partition _ _ Part _ _ _ Step) End _ _ Tail).
Qed.

Theorem exact_slot_set : forall h events last local, scoped_run h events last local ->
  forall E ps actions pool, search_pool E h events = Some ps ->
  assign_all (empty_pool (map (node_at E) ps)) events = Some (actions,pool) ->
  forall b, In b (map (node_at E) ps) <-> exists id, In (GrantBlock id b) actions.
Proof.
  intros * Run E ps actions pool Plan Hit b. split.
  - intros Inside. apply in_map_iff in Inside as (p & <- & Member).
    exact (all_slots_issued _ _ _ _ Run _ _ _ _ Plan Hit _ Member).
  - intros (id & Member).
    exact (assigned_from_pool _ _ _ _ _ (initially_idle _) Hit _ _ Member).
Qed.
