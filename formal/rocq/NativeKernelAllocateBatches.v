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


Definition allocate_batches E h batches :=
  match search_pool E h (List.concat batches) with
  | Some ps =>
      match assign_batches (empty_pool (map (node_at E) ps)) batches with
      | Some (actions,last) => Some (ps,actions,last)
      | None => None
      end
  | None => None
  end.

Theorem batch_result : forall E h batches ps actions pool,
  allocate_batches E h batches = Some (ps,actions,pool) <->
  search_pool E h (List.concat batches) = Some ps /\
  assign_batches (empty_pool (map (node_at E) ps)) batches = Some (actions,pool).
Proof.
  unfold allocate_batches. intros. split.
  - destruct (search_pool E h (List.concat batches)) as [qs|];[|discriminate].
    destruct (assign_batches _ _) as [[out last]|] eqn:Step;[|discriminate].
    intros Eq. injection Eq as <- <- <-. now split.
  - intros [Plan Run]. now rewrite Plan,Run.
Qed.

Theorem batch_repack : forall E h batches ps actions pool,
  allocate_batches E h batches = Some (ps,actions,pool) ->
  repack_nodes E h (List.concat batches) = Some (List.concat actions,pool).
Proof.
  intros * Run. apply batch_result in Run as [Plan Step].
  unfold repack_nodes. rewrite Plan. exact (batch_flat _ _ _ _ Step).
Qed.

Theorem batch_complete : forall E h batches actions pool,
  repack_nodes E h (List.concat batches) = Some (actions,pool) ->
  exists ps out, allocate_batches E h batches = Some (ps,out,pool) /\ actions = List.concat out.
Proof.
  intros * Hit. destruct (repack_parts _ _ _ _ _ Hit) as (ps & Plan & Done).
  destruct (batch_group _ _ _ _ Done) as (out & Step & Eq).
  exists ps,out. split;[apply batch_result;now split|assumption].
Qed.

Theorem batch_typed : forall h batches final, scoped_run h (List.concat batches) final [] ->
  forall E ps actions pool, allocate_batches E h batches = Some (ps,actions,pool) ->
    scoped_run h (List.concat actions) final [] /\
    node_trace E (List.concat actions) /\ Forall2 same_tickets batches actions.
Proof.
  intros * Run E ps actions pool Hit. pose proof (batch_repack _ _ _ _ _ _ Hit) as Flat.
  split;[exact (repack_closed _ _ _ Run _ _ _ Flat)|].
  split;[exact (proj1 (proj2 (repack_run _ _ _ _ Run _ _ _ Flat)))|].
  exact (batch_shapes _ _ _ _ (proj2 (proj1 (batch_result _ _ _ _ _ _) Hit))).
Qed.

Theorem batch_recycle : forall E h batches ps actions pool, reset_batches batches ->
  allocate_batches E h batches = Some (ps,actions,pool) ->
  forall before after, batches = before ++ after ->
  exists xs ys mid, actions = xs ++ ys /\
    assign_batches (empty_pool (map (node_at E) ps)) before = Some (xs,mid) /\
    assign_batches mid after = Some (ys,pool) /\
    occupied mid = [] /\ Permutation (idle mid) (map (node_at E) ps).
Proof.
  intros * Zero Hit. apply batch_result in Hit as [_ Step].
  exact (batch_reuse _ _ _ _ Zero Step).
Qed.

Theorem batch_size_minimum : forall h batches final, scoped_run h (List.concat batches) final [] ->
  forall E ps actions pool, allocate_batches E h batches = Some (ps,actions,pool) ->
  forall blocks pieces last,
    assign_batches (empty_pool blocks) batches = Some (pieces,last) ->
    length ps <= length blocks.
Proof.
  intros * Run E ps actions pool Hit blocks pieces last Assign.
  apply batch_result in Hit as [Plan _].
  rewrite (proj1 (pool_ok _ _ _ _ (proj1 Run) Plan)).
  exact (proj2 (assign_bound _ _ _ (initially_idle blocks) _ _ (batch_flat _ _ _ _ Assign))).
Qed.

Theorem batch_result_size : forall h batches final, scoped_run h (List.concat batches) final [] ->
  reset_batches batches ->
  forall E ps actions pool, allocate_batches E h batches = Some (ps,actions,pool) ->
  length ps = batch_peak batches /\ physical E (inventory h) ps /\
  Permutation (idle pool) (map (node_at E) ps) /\ occupied pool = [].
Proof.
  intros * Run Zero E ps actions pool Hit. apply batch_result in Hit as [Plan Done].
  destruct (pool_ok _ _ _ _ (proj1 Run) Plan) as [Size Valid].
  destruct (batch_empty_again _ _ _ _ Zero Done) as [Empty Perm].
  rewrite (batch_water _ Zero) in Size. auto.
Qed.
