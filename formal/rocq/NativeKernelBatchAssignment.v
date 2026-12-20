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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Fixpoint assign_batches pool batches :=
  match batches with
  | [] => Some ([],pool)
  | batch::tail =>
      match assign_all pool batch with
      | None => None
      | Some (first,mid) =>
          match assign_batches mid tail with
          | None => None
          | Some (rest,last) => Some (first::rest,last)
          end
      end
  end.

Theorem batch_assign_cons : forall pool batch batches actions final,
  assign_batches pool (batch::batches) = Some (actions,final) <->
  exists first mid rest, actions = first::rest /\
    assign_all pool batch = Some (first,mid) /\ assign_batches mid batches = Some (rest,final).
Proof.
  intros. cbn [assign_batches]. split.
  - destruct (assign_all pool batch) as [[first mid]|] eqn:Step;[|discriminate].
    destruct (assign_batches mid batches) as [[rest last]|] eqn:End;[|discriminate].
    intros Eq. injection Eq as <- <-. exists first,mid,rest. auto.
  - intros (first & mid & rest & -> & Step & End). now rewrite Step,End.
Qed.

Theorem batch_flat : forall batches pool actions last,
  assign_batches pool batches = Some (actions,last) ->
  assign_all pool (List.concat batches) = Some (List.concat actions,last).
Proof.
  induction batches as [|batch batches IH]; intros pool actions last Run.
  - injection Run as <- <-. reflexivity.
  - apply batch_assign_cons in Run as (first & mid & rest & -> & Step & End).
    exact (assign_join _ _ _ _ Step _ _ _ (IH _ _ _ End)).
Qed.

Theorem batch_group : forall batches pool actions last,
  assign_all pool (List.concat batches) = Some (actions,last) ->
  exists pieces, assign_batches pool batches = Some (pieces,last) /\ actions = List.concat pieces.
Proof.
  induction batches as [|batch batches IH]; intros pool actions last Run.
  - injection Run as <- <-. now exists [].
  - destruct (assign_cut batch (List.concat batches) _ _ _ Run) as (p & q & mid & -> & A & B).
    destruct (IH _ _ _ B) as (pieces & Done & ->).
    exists (p::pieces). split;[|reflexivity]. apply batch_assign_cons. now exists p,mid,pieces.
Qed.

Theorem batch_shapes : forall batches pool actions last,
  assign_batches pool batches = Some (actions,last) ->
  Forall2 same_tickets batches actions.
Proof.
  induction batches as [|batch batches IH]; intros pool actions last Run.
  - injection Run as <- <-. constructor.
  - apply batch_assign_cons in Run as (first & mid & rest & -> & Step & End).
    constructor;[exact (proj1 (assign_trace _ _ _ _ Step))|exact (IH _ _ _ End)].
Qed.

Theorem batch_cut : forall before after pool actions final,
  assign_batches pool (before ++ after) = Some (actions,final) ->
  exists xs ys mid, actions = xs ++ ys /\ assign_batches pool before = Some (xs,mid) /\
    assign_batches mid after = Some (ys,final).
Proof.
  induction before as [|batch before IH]; intros after pool actions final Run.
  - now exists [],actions,pool.
  - apply batch_assign_cons in Run as (first & next & rest & -> & Step & End).
    destruct (IH _ _ _ _ End) as (xs & ys & mid & -> & A & B).
    exists (first::xs),ys,mid. split;[reflexivity|]. split;[|assumption].
    apply batch_assign_cons. now exists first,next,xs.
Qed.

Theorem batch_empty_again : forall batches blocks actions last, reset_batches batches ->
  assign_batches (empty_pool blocks) batches = Some (actions,last) ->
  occupied last = [] /\ Permutation (idle last) blocks.
Proof.
  intros * Zero Run. pose proof (batch_flat _ _ _ _ Run) as Full.
  pose proof (proj2 (assign_trace _ _ _ _ Full)) as Empty.
  change (length (occupied last) = final_load 0 (List.concat batches)) in Empty.
  rewrite (batch_reset _ Zero) in Empty. apply length_zero_iff_nil in Empty.
  pose proof (proj1 (assign_bound _ _ _ (initially_idle blocks) _ _ Full)) as Part.
  unfold pool_partition in Part. rewrite Empty in Part. now split.
Qed.

Theorem batch_reuse : forall batches blocks actions final, reset_batches batches ->
  assign_batches (empty_pool blocks) batches = Some (actions,final) ->
  forall before after, batches = before ++ after ->
  exists xs ys mid, actions = xs ++ ys /\
    assign_batches (empty_pool blocks) before = Some (xs,mid) /\
    assign_batches mid after = Some (ys,final) /\
    occupied mid = [] /\ Permutation (idle mid) blocks.
Proof.
  intros * Zero Run before after Eq. subst batches.
  destruct (batch_cut _ _ _ _ _ Run) as (xs & ys & mid & Split & A & B).
  unfold reset_batches in Zero. apply Forall_app in Zero as [First _].
  exists xs,ys,mid. exact (conj Split (conj A (conj B (batch_empty_again _ _ _ _ First A)))).
Qed.
