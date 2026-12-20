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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem same_tickets_issued : forall events actions, same_tickets events actions ->
  issued events = issued actions.
Proof.
  unfold same_tickets. induction events as [|e events IH];intros [|a actions] Eq;
    try discriminate;[reflexivity|].
  injection Eq as AB Rest. destruct e,a;try discriminate;injection AB as <-;
    simpl;now rewrite (IH _ Rest).
Qed.

Theorem key_membership : forall left right, same_live_keys left right ->
  forall id, In id (map fst (active left)) <-> In id (map fst (active right)).
Proof. intros * [_ Eq] id. now rewrite Eq. Qed.

Theorem repack_sync : forall h events last local, scoped_run h events last local ->
  forall E actions pool, repack_nodes E h events = Some (actions,pool) ->
  forall p q, events = p ++ q -> exists before after mid held small,
    actions = before ++ after /\ length before = length p /\
    scoped_run h p mid held /\ scoped_run h before (repacked h p small) (occupied small) /\
    same_live_keys mid (repacked h p small) /\ same_tickets p before /\ same_tickets q after.
Proof.
  intros * Run E actions pool Hit p q Split.
  destruct (scoped_prefix _ _ _ _ Run _ _ Split) as (mid & held & Part & _).
  destruct (repack_cut _ _ _ _ Run _ _ _ Hit _ _ Split)
    as (earlier & small & rest & extra & Eq & Head & Tail & _).
  destruct (repack_run _ _ _ _ Part _ _ _ Head) as (Shape & _ & Check & Match).
  exists earlier,rest,mid,held,small. split;[assumption|].
  split;[symmetry;now apply same_tickets_size|].
  exact (conj Part (conj Check (conj Match (conj Shape (proj1 (assign_trace _ _ _ _ Tail)))))).
Qed.

Theorem repack_at : forall h events last local, scoped_run h events last local ->
  forall E actions pool, repack_nodes E h events = Some (actions,pool) ->
  forall k, exists left right,
    replay_events h (firstn k events) = Some left /\
    replay_events h (firstn k actions) = Some right /\ same_live_keys left right.
Proof.
  intros * Run E actions pool Hit k.
  destruct (repack_sync _ _ _ _ Run _ _ _ Hit _ _ (eq_sym (firstn_skipn k events)))
    as (before & after & mid & held & small & Eq & Size & Part & Check & Match & _).
  exists mid,(repacked h (firstn k events) small). split;[exact (proj1 (proj2 Part))|].
  split;[|assumption].
  destruct (le_dec k (length events)) as [Le|Gt].
  - rewrite length_firstn,Nat.min_l in Size by assumption.
    rewrite Eq,firstn_app,<- Size,firstn_all,Nat.sub_diag,app_nil_r,Size.
    exact (proj1 (proj2 Check)).
  - assert (No : after = []).
    { apply length_zero_iff_nil.
      destruct (repack_run _ _ _ _ Run _ _ _ Hit) as (Shape & _).
      pose proof (same_tickets_size _ _ Shape) as N.
      rewrite Eq,length_app in N. rewrite length_firstn in Size. lia. }
    rewrite No,app_nil_r in Eq. rewrite Eq,firstn_all2.
    + exact (proj1 (proj2 Check)).
    + rewrite length_firstn in Size. lia.
Qed.

Theorem repack_retirement : forall h events last, scoped_run h events last [] ->
  forall E actions pool, repack_nodes E h events = Some (actions,pool) ->
  issued events = issued actions /\ Forall (retired last) (issued actions) /\
    (forall id, In id (issued events) -> forall later t, replay_events last later = Some t ->
      forall addr, arena_step t (DropBlock id addr) = None).
Proof.
  intros * Run E actions pool Hit.
  pose proof (same_tickets_issued _ _ (proj1 (repack_run _ _ _ _ Run _ _ _ Hit))) as Same.
  rewrite Same. split;[reflexivity|].
  exact (proj2 (scoped_retirement _ _ _ (repack_closed _ _ _ Run _ _ _ Hit))).
Qed.

Theorem repack_account : forall E low under owners log ids data im extra h events last local,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some h -> scoped_run h events last local ->
  forall actions pool, repack_nodes E h events = Some (actions,pool) ->
  caller_account E low under owners log ids data im extra h actions
    (repacked h events pool) (occupied pool).
Proof.
  intros * Image Log Run actions pool Hit.
  destruct (repack_run _ _ _ _ Run _ _ _ Hit) as (_ & _ & Check & _).
  eapply account_run;eassumption.
Qed.
