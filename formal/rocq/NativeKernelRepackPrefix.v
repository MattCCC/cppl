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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem repack_smaller : forall h xs mid local, scoped_run h xs mid local ->
  forall E ys actions pool, repack_nodes E h (xs ++ ys) = Some (actions,pool) ->
  exists p small, repack_nodes E h xs = Some (p,small).
Proof.
  intros * Run E ys actions pool Hit.
  destruct (repack_parts _ _ _ _ _ Hit) as (ps & Plan & Done).
  apply (proj2 (repack_space_iff _ _ _ _ Run _)).
  apply (proj1 (pool_space _ _ _)).
  exists (firstn (high_water 0 xs) ps). exact (search_head _ _ _ _ _ Plan).
Qed.

Theorem repack_continue : forall h E xs ys p small actions pool,
  repack_nodes E h xs = Some (p,small) ->
  repack_nodes E h (xs ++ ys) = Some (actions,pool) ->
  exists extra q, actions = p ++ q /\
    assign_all (grow small extra) ys = Some (q,pool) /\
    length extra + high_water 0 xs = high_water 0 (xs ++ ys).
Proof.
  intros * Start Full.
  destruct (repack_parts _ _ _ _ _ Start) as (ps & P & First).
  destruct (repack_parts _ _ _ _ _ Full) as (qs & Q & Whole).
  pose proof (proj1 (place_nodes_sound _ _ _ _ P)) as Small.
  pose proof (proj1 (place_nodes_sound _ _ _ _ Q)) as Big.
  destruct (search_grows _ _ _ _ _ _ P Q) as (more & ->).
  rewrite map_app in Whole. rewrite length_app in Big.
  destruct (assign_cut _ _ _ _ _ Whole) as (a & q & mid & Split & Before & After).
  rewrite (grow_empty _ _ _ _ First) in Before. injection Before as <- <-.
  exists (map (node_at E) more),q. split;[assumption|]. split;[assumption|].
  rewrite length_map. lia.
Qed.

Theorem repack_cut : forall h events last local, scoped_run h events last local ->
  forall E actions pool, repack_nodes E h events = Some (actions,pool) ->
  forall p q, events = p ++ q ->
  exists earlier small rest extra,
    actions = earlier ++ rest /\ repack_nodes E h p = Some (earlier,small) /\
    assign_all (grow small extra) q = Some (rest,pool) /\
    length extra + high_water 0 p = high_water 0 events.
Proof.
  intros * Run E actions pool Hit p q Split.
  destruct (scoped_prefix _ _ _ _ Run p q Split) as (mid & held & Part & _).
  subst events.
  destruct (repack_smaller _ _ _ _ Part _ _ _ _ Hit) as (earlier & small & Head).
  destruct (repack_continue _ _ _ _ _ _ _ _ Head Hit) as (extra & rest & A & B & C).
  now exists earlier,small,rest,extra.
Qed.

Theorem repack_firstn : forall h events last local, scoped_run h events last local ->
  forall E actions pool, repack_nodes E h events = Some (actions,pool) ->
  forall k, k <= length events -> exists small,
  repack_nodes E h (firstn k events) = Some (firstn k actions,small).
Proof.
  intros * Run E actions pool Hit k Size.
  destruct (repack_cut _ _ _ _ Run _ _ _ Hit _ _ (eq_sym (firstn_skipn k events)))
    as (earlier & small & rest & extra & Split & Head & _).
  destruct (repack_parts _ _ _ _ _ Head) as (_ps & _ & Done).
  pose proof (same_tickets_size _ _ (proj1 (assign_trace _ _ _ _ Done))) as Eq.
  rewrite length_firstn,Nat.min_l in Eq by assumption.
  assert (Earlier : firstn k actions = earlier).
  { rewrite Split,firstn_app,Eq. now rewrite firstn_all,Nat.sub_diag,app_nil_r. }
  exists small. now rewrite Earlier.
Qed.

Theorem repack_no_growth : forall h E xs ys p small actions pool,
  repack_nodes E h xs = Some (p,small) ->
  repack_nodes E h (xs ++ ys) = Some (actions,pool) ->
  high_water 0 ys <= high_water 0 xs -> final_load 0 xs = 0 ->
  exists q, actions = p ++ q /\ assign_all small ys = Some (q,pool).
Proof.
  intros * Head Full Le Empty.
  destruct (repack_continue _ _ _ _ _ _ _ _ Head Full) as (extra & q & Split & End & Size).
  rewrite water_append,Empty in Size. assert (Zero : length extra = 0) by lia.
  apply length_zero_iff_nil in Zero. subst extra.
  assert (Same : grow small [] = small).
  { destruct small as [used free]. unfold grow. cbn [idle occupied]. now rewrite app_nil_r. }
  rewrite Same in End. now exists q.
Qed.
