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

Definition conforms E R D x y (o : outcome state rv) :=
  match o with
  | Returned _ result => result = predict_answer R D x y
  | Raised _ e => only_allocation e /\ served E e
  | _ => False
  end.

Theorem conformity : forall E R D x y o, increasing R -> increasing D ->
  rows_fit R -> rows_fit D ->
  (precise_exit E R D x y o <-> conforms E R D x y o).
Proof.
  intros E R D x y [s r|s e| |] Left Right Fit Valid;try reflexivity.
  exact (diagnosis_iff _ _ _ _ _ Left Right Fit Valid).
Qed.

Theorem observed_diagnosis : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall depth o, builder_subtract E (RLoc p) (RLoc q) depth (State V m) = Some o ->
  precise_exit E R D x y o /\ conforms E R D x y o.
Proof.
  intros * Scan depth o Run.
  destruct (observed_ranges E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan)
    as (I & FR & X & J & FD & Y).
  apply observation_exact in Scan as [_ Check].
  apply check_nested_exact in Check as (Live & _ & L & H & _).
  apply read_nested_exact in L as (Get & _). apply read_nested_exact in H as (Get' & _).
  pose proof (answered_at_depth E (RLoc p) (RLoc q) V m R D x y
    (stacked_below V m Live) Get Get' FR I X FD J Y depth o Run) as Answer.
  exact (conj Answer (proj1 (conformity _ _ _ _ _ _ I J FR FD) Answer)).
Qed.

Theorem observed_return : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall depth returned result, builder_subtract E (RLoc p) (RLoc q) depth (State V m) =
    Some (Returned returned result) ->
  result = predict_answer R D x y /\ memory returned = V /\ m <= next returned /\
  observe_pair E low under args log ids data V (next returned) p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))).
Proof.
  intros * Scan * Run.
  pose proof (proj2 (observed_diagnosis E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan depth _ Run)) as Answer.
  destruct (observed_execution E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan)
    as (o & _ & Unique & Post & Next).
  specialize (Unique _ _ Run). subst o. cbn [exit_state] in Next.
  destruct Post as [[Keep [Clock _]] _]. rewrite Keep in Next.
  exact (conj Answer (conj Keep (conj (proj1 Clock) Next))).
Qed.

Theorem observed_return_agreement : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall depth returned result, builder_subtract E (RLoc p) (RLoc q) depth (State V m) =
    Some (Returned returned result) ->
  forall F k fuel s answer, m <= k ->
  builder_subtract F (RLoc p) (RLoc q) fuel (State V k) = Some (Returned s answer) ->
  result = answer.
Proof.
  intros * Scan * Run * Later Other.
  pose proof (proj1 (observed_return E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ Run)) as First.
  destruct (observed_ranges E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan)
    as (I & FR & X & J & FD & Y).
  apply observation_exact in Scan as [_ Check].
  apply check_nested_exact in Check as (Live & _ & L & H & _).
  apply read_nested_exact in L as (Get & _). apply read_nested_exact in H as (Get' & _).
  pose proof (answered_at_depth F (RLoc p) (RLoc q) V k R D x y
    (below_later m k V (stacked_below V m Live) Later) Get Get' FR I X FD J Y fuel _ Other) as Second.
  rewrite First. symmetry. exact (predicted_answer_exact _ _ _ _ _ I J Second).
Qed.
