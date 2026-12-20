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


Definition batch_peak batches := fold_right Nat.max 0 (map (high_water 0) batches).
Definition reset_batches batches := Forall (fun batch => final_load 0 batch = 0) batches.

Theorem batch_bound : forall batches k,
  batch_peak batches <= k <-> Forall (fun batch => high_water 0 batch <= k) batches.
Proof.
  induction batches as [|batch batches IH];intros k.
  - split;intros;[constructor|exact (Nat.le_0_l k)].
  - rewrite Forall_cons_iff,<- IH. unfold batch_peak. simpl. lia.
Qed.

Theorem batch_witness : forall batches, batches <> [] ->
  exists batch, In batch batches /\ high_water 0 batch = batch_peak batches.
Proof.
  induction batches as [|batch batches IH];intros Nonempty;[contradiction|].
  destruct (le_dec (batch_peak batches) (high_water 0 batch)) as [Le|Gt].
  - exists batch. split;[now left|]. unfold batch_peak in *. simpl. lia.
  - assert (More : batches <> []).
    { intros ->. unfold batch_peak in Gt. simpl in Gt. lia. }
    destruct (IH More) as (later & Member & Hit).
    exists later. split;[now right|]. unfold batch_peak in *. simpl. lia.
Qed.

Theorem batch_join : forall batches more,
  batch_peak (batches ++ more) = Nat.max (batch_peak batches) (batch_peak more).
Proof. induction batches;intros;[reflexivity|]. unfold batch_peak in *. simpl. rewrite IHbatches. lia. Qed.

Theorem batch_reset : forall batches, reset_batches batches ->
  final_load 0 (List.concat batches) = 0.
Proof.
  unfold reset_batches. intros * OK. induction OK;[reflexivity|].
  cbn [List.concat]. now rewrite load_append,H.
Qed.

Theorem batch_water : forall batches, reset_batches batches ->
  high_water 0 (List.concat batches) = batch_peak batches.
Proof.
  unfold reset_batches. intros * OK. induction OK;[reflexivity|].
  cbn [List.concat]. now rewrite water_append,H,IHOK.
Qed.

Theorem batch_alarm_clear : forall batches, reset_batches batches ->
  forall limit, alarm limit 0 (List.concat batches) = None <->
    Forall (fun events => alarm limit 0 events = None) batches.
Proof.
  intros * Zero limit. rewrite alarm_clear,(batch_water _ Zero),batch_bound.
  rewrite !Forall_forall. split; intros H events Inside;
    specialize (H _ Inside);[apply alarm_clear|apply alarm_clear in H];assumption.
Qed.

Theorem batch_limit_exact : forall h batches last, reset_batches batches ->
  scoped_run h (List.concat batches) last [] ->
  forall limit, peak_limit h (List.concat batches) limit <->
    Forall (fun events => high_water 0 events <= limit) batches.
Proof.
  intros * Zero Run limit.
  now rewrite (peak_exact _ _ _ _ Run),(batch_water _ Zero),batch_bound.
Qed.

Theorem batch_first_alarm : forall before batch after, reset_batches before ->
  forall limit k, batch_peak before <= limit -> alarm limit 0 batch = Some k ->
    alarm limit 0 (List.concat (before ++ batch :: after)) =
      Some (length (List.concat before) + k).
Proof.
  intros * Zero limit k Le Hit.
  assert (Clear : alarm limit 0 (List.concat before) = None).
  { now rewrite alarm_clear,(batch_water _ Zero). }
  rewrite concat_app,(alarm_after _ _ _ Clear),(batch_reset _ Zero).
  cbn [List.concat]. now rewrite (alarm_before _ _ _ _ Hit).
Qed.
