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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


(* Execute allocation actions using fixed-size table nodes. The
   reordered addresses describe the ledger only, not source pointers. *)
Definition repack_nodes E h events :=
  match search_pool E h events with
  | Some ps => assign_all (empty_pool (map (node_at E) ps)) events
  | None => None
  end.

Definition node_realization E h events actions :=
  same_tickets events actions /\ node_trace E actions /\
  exists last local, scoped_run h actions last local.

Theorem repack_parts : forall E h events actions pool,
  repack_nodes E h events = Some (actions,pool) ->
  exists ps, search_pool E h events = Some ps /\
    assign_all (empty_pool (map (node_at E) ps)) events = Some (actions,pool).
Proof.
  unfold repack_nodes. intros * Hit. destruct (search_pool E h events) as [ps|];
    [now exists ps|discriminate].
Qed.

Theorem repack_ready : forall h events last local, scoped_run h events last local ->
  forall E, space_for E (inventory h) (high_water 0 events) ->
  exists actions pool, repack_nodes E h events = Some (actions,pool).
Proof.
  intros * Run E Space. destruct (proj2 (pool_space _ _ _) Space) as (ps & Plan).
  unfold repack_nodes. rewrite Plan. apply (proj2 (scoped_assignment _ _ _ _ Run _)).
  rewrite length_map,(proj1 (pool_ok _ _ _ _ (proj1 Run) Plan)).
  exact (peak_sound _ _ _ _ Run).
Qed.

Theorem repack_run : forall h events last local, scoped_run h events last local ->
  forall E actions pool, repack_nodes E h events = Some (actions,pool) ->
    same_tickets events actions /\ node_trace E actions /\
    scoped_run h actions (repacked h events pool) (occupied pool) /\
    same_live_keys last (repacked h events pool).
Proof.
  intros * Run E actions pool Repacked.
  destruct (repack_parts _ _ _ _ _ Repacked) as (ps & Plan & Done).
  destruct (pool_ok _ _ _ _ (proj1 Run) Plan) as (_ & Separate & Fits).
  split;[exact (proj1 (assign_trace _ _ _ _ Done))|].
  split.
  - refine (assigned_nodes events E (map (node_at E) ps) _ _ _ _ (initially_idle _) Done).
    apply node_block_list. now exists ps.
  - exact (conj (scoped_assignment_run _ _ _ _ Run _ _ _ Separate Done)
      (scoped_assignment_keys _ _ _ _ Run _ _ _ Done)).
Qed.

Theorem repack_realizes : forall h events last local, scoped_run h events last local ->
  forall E actions pool, repack_nodes E h events = Some (actions,pool) ->
  node_realization E h events actions.
Proof.
  intros * Run E actions pool Repacked.
  destruct (repack_run _ _ _ _ Run _ _ _ Repacked) as (Same & Nodes & Check & _).
  split;[assumption|]. split;[assumption|]. now exists (repacked h events pool),(occupied pool).
Qed.

Theorem realization_space : forall E h events actions, node_realization E h events actions ->
  space_for E (inventory h) (high_water 0 events).
Proof.
  intros * (Same & Nodes & last & local & Run).
  exact (equivalent_peak_space _ _ _ _ _ _ Same Run Nodes).
Qed.

Theorem repack_complete : forall h events last local, scoped_run h events last local ->
  forall E, (exists actions, node_realization E h events actions) <->
    exists actions pool, repack_nodes E h events = Some (actions,pool).
Proof.
  intros * Run E. split.
  - intros (actions & Witness). exact (repack_ready _ _ _ _ Run _ (realization_space _ _ _ _ Witness)).
  - intros (actions & pool & Hit). exists actions. exact (repack_realizes _ _ _ _ Run _ _ _ Hit).
Qed.

Theorem repack_impossible : forall h events last local, scoped_run h events last local ->
  forall E, repack_nodes E h events = None <-> forall actions, ~ node_realization E h events actions.
Proof.
  intros * Run E. split.
  - intros No actions W.
    destruct (proj1 (repack_complete _ _ _ _ Run E) (ex_intro _ actions W)) as (a & p & Hit).
    congruence.
  - intros No. destruct (repack_nodes E h events) as [[actions pool]|] eqn:Hit;[|reflexivity].
    exfalso. exact (No actions (repack_realizes _ _ _ _ Run _ _ _ Hit)).
Qed.

Theorem repack_closed : forall h events last, scoped_run h events last [] ->
  forall E actions pool, repack_nodes E h events = Some (actions,pool) ->
    scoped_run h actions last [].
Proof.
  intros * Run E actions pool Hit.
  destruct (repack_parts _ _ _ _ _ Hit) as (ps & _ & Done).
  destruct (scoped_assignment_closed _ _ _ Run _ _ _ Done) as (Empty & _ & Eq).
  destruct (repack_run _ _ _ _ Run _ _ _ Hit) as (_ & _ & Check & _).
  now rewrite Empty,Eq in Check.
Qed.
