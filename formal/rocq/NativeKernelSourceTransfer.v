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
From CppL Require Import NativeKernelCopyRetries NativeKernelObservedRecovery.
From CppL Require Import NativeKernelSourcePrediction.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem source_returns_iff : forall E M n a t R, retry_source M a t R n ->
  (source_prediction E n t = CopyFits <->
   exists d s z, copy_local E a d (State M n) = Some (Returned s z)).
Proof.
  intros * Table. split.
  - intros Fits. destruct (source_completion E M n a t R Table)
      as ([s z|s e| |] & (d & Done) & Post);try contradiction.
    + exists d,s,z. exact (Done d (le_n d)).
    + destruct Post as (_ & _ & k & j & Refused & _). congruence.
  - intros (d & s & z & Done).
    exact (proj1 (source_at_depth E M n a t R Table d (Returned s z) Done)).
Qed.

Theorem source_raises_iff : forall E M n a t R, retry_source M a t R n ->
  forall e, (exists k j, source_prediction E n t = CopyStops k j e) <->
    exists d s, copy_local E a d (State M n) = Some (Raised s e).
Proof.
  intros * Table e. split.
  - intros (k & j & Pred). destruct (source_completion E M n a t R Table)
      as ([s z|s err| |] & (d & Done) & Post);try contradiction.
    + destruct Post as [Fits _]. congruence.
    + destruct Post as (_ & _ & p & q & Fault & _).
      assert (e = err) by congruence. subst err. exists d,s. exact (Done d (le_n d)).
  - intros (d & s & Done).
    destruct (source_at_depth E M n a t R Table d (Raised s e) Done)
      as (_ & _ & k & j & Pred & _).
    now exists k,j.
Qed.

Theorem success_transfer : forall E h M n a t R, arena_ok h -> retry_source M a t R n ->
  forall d s z, planned_local E h n t a d (State M n) = Some (Returned s z) ->
  copy_local E a d (State M n) = Some (Returned s z) /\
  space_for E (inventory h) (length (cells t)).
Proof.
  intros * Ok (Tree & Bound & Rows & Fit) d s z Done.
  pose proof (proj1 (simulation_at_depth E h M n a t R Ok Tree Bound Rows Fit d
    (Returned s z) Done)) as Pred.
  pose proof (proj1 (proj1 (predict_ready E h n t) Pred)) as Space.
  unfold planned_local in Done. rewrite (clone_unchanged _ _ _ _ Space) in Done.
  exact (conj Done Space).
Qed.

Theorem placement_iff_transfer : forall E h M n a t R, arena_ok h -> retry_source M a t R n ->
  forall d s z, copy_local E a d (State M n) = Some (Returned s z) ->
  (planned_local E h n t a d (State M n) = Some (Returned s z) <->
    space_for E (inventory h) (length (cells t))).
Proof.
  intros * Ok Table d s z Original. split.
  - intros Done. exact (proj2 (success_transfer E h M n a t R Ok Table d s z Done)).
  - intros Space. unfold planned_local. now rewrite (clone_unchanged _ _ _ _ Space).
Qed.
