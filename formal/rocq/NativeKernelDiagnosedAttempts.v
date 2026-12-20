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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem diagnosed_attempts : forall E low under args log ids data p q M n a b im extra
  R x l D y r t u s os last, attempts E (RLoc p) (RLoc q) s os last ->
  observe_pair E low under args log ids data (memory s) (next s) p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  Forall (conforms E R D x y) os.
Proof.
  intros * Run. induction Run as [s|s depth o rest last Done More IH];intros Scan.
  - constructor.
  - destruct s as [V m]. cbn [memory next] in Scan.
    constructor.
    + exact (proj2 (observed_diagnosis E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan depth o Done)).
    + destruct (observed_execution E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan)
        as (out & _ & Unique & _ & Later).
      specialize (Unique _ _ Done). subst out. exact (IH Later).
Qed.

Theorem returned_search : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall os last, attempts E (RLoc p) (RLoc q) (State V m) os last ->
  forall s answer, In (Returned s answer) os -> answer = predict_answer R D x y.
Proof.
  intros * Scan os last Attempts s answer ReturnedHere.
  pose proof (diagnosed_attempts E low under args log ids data p q M n a b im extra
    R x l D y r t u _ _ _ Attempts Scan) as Good.
  exact (proj1 (Forall_forall _ _) Good (Returned s answer) ReturnedHere).
Qed.

Theorem reported_search : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall os last, attempts E (RLoc p) (RLoc q) (State V m) os last ->
  forall s err, In (Returned s (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err))) os ->
  (err = malformed (detail Coefficient) /\
   exists i v c, first_fault R D = Some (v,c) /\ rejected_row R D i v c /\
     forall j w z, rejected_row R D j w z -> i = j /\ v = w /\ c = z) \/
  (err = malformed (detail Constant) /\ rows_fit (subtract_rows D R) /\ ~ fits_wide (x-y)).
Proof.
  intros * Scan os last Attempts s err Here.
  pose proof (returned_search E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Attempts _ _ Here) as Eq.
  destruct (observed_ranges E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan)
    as (I & FR & _ & J & FD & _).
  unfold predict_answer in Eq. destruct (predict_site R D x y) as [[|]|] eqn:Site;[| |discriminate].
  - left. split;[now injection Eq|].
    pose proof (proj1 (diagnose_coefficient _ _ _ _ I J FR FD) Site) as Bad.
    exact (fault_search _ _ I J (proj2 (row_fault_iff _ _ I J FR FD) Bad)).
  - right. split;[now injection Eq|]. exact (proj1 (diagnose_constant _ _ _ _ I J FR FD) Site).
Qed.

Theorem success_search : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall os last, attempts E (RLoc p) (RLoc q) (State V m) os last ->
  forall s answer, In (Returned s answer) os ->
  ((exists payload, answer = expression_success payload) <-> difference_fits R D x y).
Proof.
  intros * Scan os last Attempts s answer Here.
  rewrite (returned_search E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Attempts _ _ Here).
  destruct (observed_ranges E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan)
    as (I & FR & _ & J & FD & _).
  rewrite <- (diagnose_success _ _ _ _ I J FR FD).
  unfold predict_answer. destruct (predict_site R D x y) as [site|].
  - split;[intros [payload Eq]|];discriminate.
  - split;[reflexivity|intros _;eexists;reflexivity].
Qed.
