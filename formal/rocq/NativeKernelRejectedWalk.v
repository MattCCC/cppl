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
From CppL Require Import NativeKernelRowFault NativeKernelFaultPersistence NativeKernelFirstFault NativeKernelFaultDecision NativeKernelPredictDiagnostic NativeKernelSubtractDiagnosticSpec NativeKernelSourceDiagnosis.
From CppL Require Import NativeKernelObservedDiagnosis.
From CppL Require Import NativeKernelPredictedPhase.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem rejected_walk : forall E reserve a c b d h u R D steps pre view how x y src dst site,
  increasing R -> increasing D -> predict_site R D x y = Some site ->
  managed E (automatic E reserve) a c b d h u 0 src dst steps ->
  walk_result E a c b d h u R D steps pre view how ->
  (phase x y how = Some site /\ after_constant x y how = Overflow) \/
  (exists e, how = Failed e /\ rejected_request E reserve steps e).
Proof.
  intros * Left Right Predict Plan Walk.
  assert (Ready : (forall e, how <> Failed e) ->
    phase x y how = Some site /\ after_constant x y how = Overflow).
  { intros Grant. pose proof (predicted_phase E a c b d h u R D steps pre view how x y
      Left Right Walk Grant) as Actual. rewrite Predict in Actual. split;[exact Actual|].
    apply diagnostic_iff_overflow. now exists site. }
  destruct how as [| |e].
  - left. apply Ready. discriminate.
  - left. apply Ready. discriminate.
  - right. exists e. split;[reflexivity|]. split.
    + destruct Walk as (prefix & v & z & tail & _ & _ & Kind & _). exact Kind.
    + exact (NativeKernelAutomaticSubtract.last_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plan Walk).
Qed.

Theorem offered_report : forall E n x y how s site,
  phase x y how = Some site ->
  delivered E n x y how s = reported_exit s site (text_request E n site).
Proof.
  intros * Phase. destruct how;cbn [phase] in Phase;try discriminate.
  - destruct (in_kind (KI 128) (x-y)) eqn:Bound in Phase;[discriminate|].
    injection Phase as <-. cbn [delivered phase]. now rewrite Bound.
  - injection Phase as <-. reflexivity.
Qed.

Theorem reporting_work : forall E a c b d h u R D steps pre view how x y site,
  walk_result E a c b d h u R D steps pre view how -> phase x y how = Some site ->
  match site with
  | Constant => how = Continue /\ length steps = length D /\ rows_fit (subtract_rows D R)
  | Coefficient => how = Overflow /\ 0 < length steps <= length D
  end.
Proof.
  intros * Walk Phase.
  pose proof (proj1 (walk_limit _ _ _ _ _ _ _ _ _ _ _ _ _ Walk)) as Size.
  destruct how;cbn [phase] in Phase;try discriminate.
  - destruct (in_kind (KI 128) (x-y)) eqn:Bound in Phase;[discriminate|].
    injection Phase as <-. destruct Walk as (Count & _ & f & g & t & _ & _ & Fit).
    exact (conj eq_refl (conj Count Fit)).
  - injection Phase as <-. destruct Walk as (prefix & v & z & tail & _ & Count & _).
    split;[reflexivity|lia].
Qed.

Theorem matched_reports : forall E F n m site x y how s w,
  phase x y how = Some site -> text_request F m site = text_request E n site ->
  (delivered E n x y how s = Returned s (Some (rejection site)) /\
   delivered F m x y how w = Returned w (Some (rejection site)) /\
   text_request E n site = None) \/
  (exists e, text_request E n site = Some e /\ only_allocation e /\
   delivered E n x y how s = Raised s e /\ delivered F m x y how w = Raised w e).
Proof.
  intros * Site Same.
  rewrite (offered_report E n x y how s site Site),(offered_report F m _ _ _ w _ Site),Same.
  pose proof (diagnostic_status E n site) as Status.
  destruct (text_request E n site) as [e|] eqn:Result.
  - right. exists e. exact (conj eq_refl (conj Status (conj eq_refl eq_refl))).
  - left. exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.
