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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Definition repacked h events pool :=
  Arena (serial h + grant_count events) (occupied pool ++ active h).

Definition same_live_keys left right :=
  serial left = serial right /\ map fst (active left) = map fst (active right).

Theorem scoped_assignment : forall h events last local, scoped_run h events last local ->
  forall blocks, (exists actions pool, assign_all (empty_pool blocks) events = Some (actions,pool))
    <-> peak_limit h events (length blocks).
Proof.
  intros * Run blocks. rewrite (peak_exact _ _ _ _ Run).
  pose proof (scoped_keeps _ _ _ _ Run) as Safe.
  destruct Run as [OK [Replay Own]]. destruct h as [n reserve].
  exact (assignment_exact events blocks _ n [] reserve last (initially_idle blocks)
    eq_refl Safe Replay).
Qed.

Theorem scoped_assignment_keys : forall h events last local, scoped_run h events last local ->
  forall blocks actions pool, assign_all (empty_pool blocks) events = Some (actions,pool) ->
  same_live_keys last (repacked h events pool).
Proof.
  intros * Run blocks actions pool Assign.
  pose proof (scoped_keeps _ _ _ _ Run) as Safe.
  destruct Run as [OK [Replay Own]]. pose proof (serial_exact _ _ _ Replay) as Serial.
  split;[exact Serial|]. destruct h as [n reserve].
  destruct (assignment_possible events blocks _ n [] reserve last (initially_idle blocks)
    eq_refl Safe Replay (proj2 (assign_bound _ _ _ (initially_idle blocks) _ _ Assign)))
    as (more & final & tail & Done & Eq & Keys).
  rewrite Assign in Done. injection Done as <- <-.
  rewrite Eq. cbn [active repacked]. rewrite !map_app,Keys. reflexivity.
Qed.

Theorem scoped_assignment_run : forall h events last local, scoped_run h events last local ->
  forall blocks actions pool, disjoint (blocks ++ inventory h) ->
  assign_all (empty_pool blocks) events = Some (actions,pool) ->
  scoped_run h actions (repacked h events pool) (occupied pool).
Proof.
  intros * [OK [Replay Own]] blocks actions pool Separate Assign.
  pose proof (assign_initial events h blocks actions pool Separate (replay_numbered _ _ _ Replay)
    Assign) as Run.
  split;[assumption|]. split;[exact Run|].
  split;[exact (replay_preserves _ _ _ OK Run)|].
  exists (occupied pool). split;[reflexivity|apply Permutation_refl].
Qed.

Theorem scoped_assignment_width : forall h events last local, scoped_run h events last local ->
  forall blocks actions pool, assign_all (empty_pool blocks) events = Some (actions,pool) ->
  length (occupied pool) = length local /\ length (idle pool) + length local = length blocks.
Proof.
  intros * Run blocks actions pool Assign.
  pose proof (pool_total _ _ (proj1 (assign_bound _ _ _ (initially_idle blocks) _ _ Assign))) as Total.
  pose proof (proj2 (assign_trace _ _ _ _ Assign)) as Width.
  change (length (occupied pool) = final_load 0 events) in Width.
  rewrite (scoped_load _ _ _ _ Run) in Width. lia.
Qed.

Theorem scoped_assignment_closed : forall h events last, scoped_run h events last [] ->
  forall blocks actions pool, assign_all (empty_pool blocks) events = Some (actions,pool) ->
  occupied pool = [] /\ Permutation (idle pool) blocks /\ repacked h events pool = last.
Proof.
  intros * Run blocks actions pool Assign.
  pose proof (proj1 (scoped_assignment_width _ _ _ _ Run _ _ _ Assign)) as Empty.
  apply length_zero_iff_nil in Empty.
  pose proof (proj1 (assign_bound _ _ _ (initially_idle blocks) _ _ Assign)) as Part.
  unfold pool_partition in Part. rewrite Empty in Part.
  split;[assumption|]. split;[exact Part|]. unfold repacked. rewrite Empty.
  destruct Run as [_ [Replay Own]]. rewrite <- (serial_exact _ _ _ Replay).
  pose proof (no_local_blocks _ _ Own) as Free.
  destruct last as [n live]. cbn [active serial] in *. now subst.
Qed.

Theorem scoped_assignment_limits : forall h events last local, scoped_run h events last local ->
  forall blocks actions pool, disjoint (blocks ++ inventory h) ->
  assign_all (empty_pool blocks) events = Some (actions,pool) ->
  forall limit, peak_limit h actions limit <-> peak_limit h events limit.
Proof.
  intros * Run blocks actions pool Separate Assign limit.
  pose proof (scoped_assignment_run _ _ _ _ Run _ _ _ Separate Assign) as Other.
  rewrite (peak_exact _ _ _ _ Other),(peak_exact _ _ _ _ Run).
  now rewrite (proj2 (same_tickets_pressure _ _ (proj1 (assign_trace _ _ _ _ Assign)) 0)).
Qed.
