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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem stopped_terms_unfit : forall E a c b d h u R D steps pre view,
  increasing R -> increasing D -> walk_result E a c b d h u R D steps pre view Overflow ->
  ~ rows_fit (subtract_rows D R).
Proof.
  intros * Left Right Stop Fit.
  apply (overflow_excludes_result E a c b d h u R D steps pre view 0%Z 0%Z Overflow Left Right Stop eq_refl).
  split;[exact Fit|]. unfold fits_wide. lia.
Qed.

Theorem predicted_phase : forall E a c b d h u R D steps pre view how x y,
  increasing R -> increasing D -> walk_result E a c b d h u R D steps pre view how ->
  (forall e, how <> Failed e) -> phase x y how = predict_site R D x y.
Proof.
  intros * Left Right Walk Granted. unfold predict_site.
  destruct how as [| |e].
  - destruct Walk as (_ & _ & f & g & t & _ & _ & Fit).
    rewrite (fit_search _ _ Left Right Fit). reflexivity.
  - destruct Walk as (prefix & v & z & tail & -> & _ & _ & f & g & t & _ & old & At & Bad & _).
    destruct (first_fault R (prefix ++ (v,z)::tail)) as [item|] eqn:Find;[reflexivity|].
    assert (Member : In (v,z) (prefix ++ (v,z)::tail)) by (apply in_or_app;right;now left).
    pose proof (search_member _ _ Find v z Member) as Fit.
    pose proof (final_coefficient _ _ _ _ _ _ Left Right At) as Final.
    rewrite coeff_subtract_rows,(coeff_member _ v z Right) in Final by
      (apply in_or_app;right;now left).
    rewrite Final in Fit. rewrite (proj2 (wide_in_kind _) Fit) in Bad. discriminate.
  - exfalso. exact (Granted e eq_refl).
Qed.

Theorem prediction_when_reported : forall E a c b d h u R D steps pre view how x y site,
  increasing R -> increasing D -> walk_result E a c b d h u R D steps pre view how ->
  phase x y how = Some site -> predict_answer R D x y = rejection site.
Proof.
  intros * Left Right Walk Report.
  assert (Granted : forall e, how <> Failed e) by (intros e ->;discriminate).
  unfold predict_answer.
  rewrite <- (predicted_phase E a c b d h u R D steps pre view how x y Left Right Walk Granted),Report.
  reflexivity.
Qed.

Theorem delivered_agreement : forall E a c b d h u R D steps pre view how x y F n s out,
  increasing R -> increasing D -> walk_result E a c b d h u R D steps pre view how ->
  delivered F n x y how s = Returned s out ->
  match out with
  | None => predict_answer R D x y = expression_success (enc_expression (subtract_rows D R) (x-y))
  | Some err => predict_answer R D x y = err /\
      exists site, err = rejection site /\ text_request F n site = None
  end.
Proof.
  intros * Left Right Walk ReturnedOk.
  assert (Granted : forall e, how <> Failed e).
  { intros e Eq. subst how. discriminate. }
  pose proof (predicted_phase E a c b d h u R D steps pre view how x y Left Right Walk Granted) as Site.
  assert (Delivered : match phase x y how with
    | Some site => reported_exit s site (text_request F n site)
    | None => Returned s None end = Returned s out).
  { destruct how;[exact ReturnedOk|exact ReturnedOk|discriminate]. }
  unfold predict_answer. rewrite <- Site.
  destruct (phase x y how) as [site|] eqn:Phase.
  - unfold reported_exit in Delivered.
    destruct (text_request F n site) as [e|] eqn:Text;[discriminate|].
    injection Delivered as <-. split;[reflexivity|exists site;auto].
  - injection Delivered as <-. reflexivity.
Qed.
