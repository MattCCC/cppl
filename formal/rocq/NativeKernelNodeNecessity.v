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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Lemma transferred_block : forall h e t id b, arena_step h e = Some t ->
  In (id,b) (active t) -> In (id,b) (active h) \/ e = GrantBlock id b.
Proof.
  intros * Step InT. destruct e as [new c|old addr].
  - apply permit_block in Step as [_ [_ ->]]. destruct InT as [Eq|Prev].
    + injection Eq as -> ->. now right.
    + now left.
  - apply drop_block in Step as (c & rest & Take & _ & ->).
    left. eapply Permutation_in;[exact (Permutation_sym (take_perm _ _ _ _ Take))|].
    now right.
Qed.

Theorem acquired_block : forall events h t id b, replay_events h events = Some t ->
  In (id,b) (active t) -> In (id,b) (active h) \/ In (GrantBlock id b) events.
Proof.
  induction events as [|e events IH]; intros h t id b Run Member.
  - injection Run as <-. now left.
  - destruct (replay_cons_step _ _ _ _ Run) as (mid & Step & End).
    destruct (IH _ _ _ _ End Member) as [Earlier|Inside];[|right;now right].
    destruct (transferred_block _ _ _ _ _ Step Earlier);[now left|right;now left].
Qed.

Theorem scoped_member : forall h events last local, scoped_run h events last local ->
  forall id b, In (id,b) local -> In (GrantBlock id b) events.
Proof.
  intros * [_ [Run Own]] id b Inside.
  assert (Member : In (id,b) (active last)).
  { eapply Permutation_in;[exact (owns_inventory _ _ _ Own)|].
    apply in_or_app. now left. }
  destruct (acquired_block _ _ _ _ _ Run Member) as [Old|New];[|assumption].
  exfalso. apply (owns_separation _ _ _ Own id).
  - exact (in_map (@fst nat block) _ (id,b) Inside).
  - exact (in_map (@fst nat block) _ (id,b) Old).
Qed.

Theorem live_nodes : forall h events last local, scoped_run h events last local ->
  forall E, node_trace E events -> Forall (node_block E) (map snd local).
Proof.
  intros * Run E Nodes. apply Forall_forall. intros b Inside.
  apply in_map_iff in Inside as ([id c] & Eq & Inside). cbn [snd] in Eq. subst c.
  unfold node_trace in Nodes. rewrite Forall_forall in Nodes.
  exact (Nodes _ (scoped_member _ _ _ _ Run _ _ Inside)).
Qed.

Theorem local_physical : forall h events last local, scoped_run h events last local ->
  forall E, node_trace E events ->
  exists ps, map snd local = map (node_at E) ps /\
    length ps = length local /\ physical E (inventory h) ps.
Proof.
  intros * Run E Nodes.
  destruct (proj1 (node_block_list _ _) (live_nodes _ _ _ _ Run _ Nodes))
    as (ps & Blocks & All).
  exists ps. split;[assumption|]. split.
  - pose proof (f_equal (@length block) Blocks) as Size. now rewrite !length_map in Size.
  - split;[|assumption]. rewrite <- Blocks.
    pose proof (proj2 (proj2 Run)) as Own.
    exact (proj2 (permute_scan _ _ (owns_blocks _ _ _ Own)) (proj2 (proj2 (proj1 Own)))).
Qed.

Theorem node_peak_space : forall h events last local, scoped_run h events last local ->
  forall E, node_trace E events -> space_for E (inventory h) (high_water 0 events).
Proof.
  intros * Run E Nodes.
  destruct (peak_achieved _ _ _ _ Run) as (p & q & mid & held & Split & Part & Height).
  rewrite Split in Nodes. apply node_trace_split in Nodes as [First _].
  destruct (local_physical _ _ _ _ Part _ First) as (ps & _ & Size & Physical).
  rewrite <- Height,<- Size. apply placed_capacity.
  exact (proj2 (layout_placement _ _ _ (proj2 (proj2 (proj1 Run)))) Physical).
Qed.

Theorem equivalent_peak_space : forall h events E actions last local,
  same_tickets events actions -> scoped_run h actions last local -> node_trace E actions ->
  space_for E (inventory h) (high_water 0 events).
Proof.
  intros * Eq Run Nodes. rewrite (proj2 (same_tickets_pressure _ _ Eq 0)).
  exact (node_peak_space _ _ _ _ Run _ Nodes).
Qed.
