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
From CppL Require Import NativeKernelPeakOccupancy.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Definition uses_addresses events addresses :=
  forall id b, In (GrantBlock id b) events -> In (base b) addresses.

Theorem node_separated : forall E p q, appropriate E p ->
  separate (node_at E p) (node_at E q) = true -> p <> q.
Proof.
  intros * [Size _] Gap ->.
  unfold separate in Gap. rewrite Bool.orb_diag,Z.leb_le in Gap.
  pose proof (node_bytes E (RInt (KU 32)) (RInt (KI 128))). lia.
Qed.

Theorem distinct_layout : forall E ps bs, physical E bs ps -> NoDup ps.
Proof.
  intros E ps. induction ps as [|p ps IH];intros bs [Clear Fit];[constructor|].
  apply Forall_cons_iff in Fit as [Valid Rest].
  change (disjoint (node_at E p :: map (node_at E) ps ++ bs)) in Clear.
  pose proof (disjoint_tail _ _ Clear) as Tail.
  constructor.
  - intros Inside. apply scan_exact in Clear. cbn [scan_blocks] in Clear.
    apply Bool.andb_true_iff in Clear as [Room _]. unfold room_between in Room.
    apply Bool.andb_true_iff in Room as [_ Others].
    rewrite forallb_forall in Others. apply (node_separated E p p Valid);[|reflexivity].
    apply Others. apply in_or_app. left. now apply in_map.
  - exact (IH _ (conj Tail Rest)).
Qed.

Theorem live_addresses : forall h events last local, scoped_run h events last local ->
  forall E, node_trace E events ->
  forall addresses, uses_addresses events addresses -> length local <= length addresses.
Proof.
  intros * Run E Nodes addresses All.
  destruct (local_physical _ _ _ _ Run _ Nodes) as (ps & Blocks & Size & Clear).
  rewrite <- Size. apply NoDup_incl_length;[exact (distinct_layout _ _ _ Clear)|].
  intros p Member. pose proof (in_map (node_at E) _ p Member) as Listed.
  rewrite <- Blocks in Listed. apply in_map_iff in Listed as ([id b] & Eq & Inside).
  cbn [snd] in Eq. subst b.
  exact (All _ _ (scoped_member _ _ _ _ Run _ _ Inside)).
Qed.

Theorem address_minimum : forall E h events actions, node_realization E h events actions ->
  forall addresses, uses_addresses actions addresses -> high_water 0 events <= length addresses.
Proof.
  intros * (Shape & Nodes & last & local & Run) addresses All.
  rewrite (proj2 (same_tickets_pressure _ _ Shape 0)).
  destruct (peak_achieved _ _ _ _ Run) as (p & q & mid & held & Cut & Part & At).
  rewrite <- At. rewrite Cut in Nodes,All. apply node_trace_split in Nodes as [First _].
  eapply live_addresses;[exact Part|exact First|].
  intros id b Member. apply (All id b). apply in_or_app. now left.
Qed.

Theorem assignment_addresses : forall E ps events actions pool,
  assign_all (empty_pool (map (node_at E) ps)) events = Some (actions,pool) ->
  uses_addresses actions ps.
Proof.
  intros * Hit id b Inside.
  pose proof (assigned_from_pool _ _ _ _ _ (initially_idle _) Hit _ _ Inside) as Used.
  apply in_map_iff in Used as (p & <- & Member). exact Member.
Qed.

Theorem minimal_addresses : forall h events last local, scoped_run h events last local ->
  forall E ps actions pool, search_pool E h events = Some ps ->
  assign_all (empty_pool (map (node_at E) ps)) events = Some (actions,pool) ->
  NoDup ps /\ uses_addresses actions ps /\
  (forall p, In p ps -> exists id, In (GrantBlock id (node_at E p)) actions) /\
  (forall other addresses, node_realization E h events other -> uses_addresses other addresses ->
    length ps <= length addresses).
Proof.
  intros * Run E ps actions pool Plan Hit.
  destruct (pool_ok _ _ _ _ (proj1 Run) Plan) as [Size Valid].
  split;[exact (distinct_layout _ _ _ Valid)|]. split;[exact (assignment_addresses _ _ _ _ _ Hit)|].
  split;[exact (all_slots_issued _ _ _ _ Run _ _ _ _ Plan Hit)|].
  intros other addresses Repacked Uses. rewrite Size. exact (address_minimum _ _ _ _ Repacked _ Uses).
Qed.
