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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem observed_execution : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  exists o, ends (builder_subtract E (RLoc p) (RLoc q)) (State V m) o /\
    (forall depth z, builder_subtract E (RLoc p) (RLoc q) depth (State V m) = Some z -> z = o) /\
    subtraction_exit E (RLoc p) (RLoc q) R D x y (State V m) o /\
    let s := exit_state (State V m) o in
    observe_pair E low under args log ids data (memory s) (next s) p q M n a b =
      Some (im,extra,(((R,x),l),((D,y),r),(t,u))).
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan. apply observation_exact in Scan as [Image Check].
  destruct (nested_execution E low under args im V m p q M n a b R x l D y r t u Check)
    as (o & End & Unique & Post & Next).
  exists o. split;[exact End|]. split;[exact Unique|]. split;[exact Post|].
  cbv zeta. apply observation_exact. split;[|exact Next].
  rewrite (proj1 (exit_storage _ _ _ _ _ _ _ _ _ Post)). exact Image.
Qed.

Theorem observed_success : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall depth returned payload,
  builder_subtract E (RLoc p) (RLoc q) depth (State V m) =
    Some (Returned returned (expression_success payload)) ->
  memory returned = V /\ m <= next returned /\
  payload = enc_expression (subtract_rows D R) (x-y) /\
  difference_fits R D x y /\ increasing (subtract_rows D R) /\
  observe_pair E low under args log ids data V (next returned) p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))).
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan depth returned payload Run.
  destruct (observed_execution E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as (o & _ & Unique & Post & _).
  specialize (Unique _ _ Run). subst o.
  destruct Post as [[Memory [[Time _] _]] [[Value [Fit Sorted]]|[err [Bad _]]]];[|discriminate].
  injection Value as Value. split;[exact Memory|]. split;[exact Time|].
  split;[exact Value|]. split;[exact Fit|]. split;[exact Sorted|].
  exact (observation_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan _ Time).
Qed.

Theorem observed_retries : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall os last, attempts E (RLoc p) (RLoc q) (State V m) os last ->
    Forall (decoded_exit E R D x y) os /\ memory last = V /\
    advances_store (State V m) last /\
    observe_pair E low under args log ids data (memory last) (next last) p q M n a b =
      Some (im,extra,(((R,x),l),((D,y),r),(t,u))).
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan os last Attempts.
  apply observation_exact in Scan as [Image Check].
  destruct (nested_history E low under args im p q M n a b R x l D y r t u (State V m) os last Check Attempts)
    as (Safe & Memory & Later & Next).
  split;[exact Safe|]. split;[exact Memory|]. split;[exact Later|].
  apply observation_exact. split;[rewrite Memory; exact Image|exact Next].
Qed.

Theorem observed_retries_after : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall os last tail h,
  attempts E (RLoc p) (RLoc q) (State V m) os last -> audit_events (log ++ tail) = Some h ->
  (Forall (keeps ids) tail <->
    exists more, observe_pair E low under args (log ++ tail) ids data (memory last)
      (next last) p q M n a b = Some (im,more,(((R,x),l),((D,y),r),(t,u)))).
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan os last tail h Run End.
  destruct (observed_retries E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ Run) as (_ & Memory & [Time _] & _).
  rewrite Memory.
  exact (observation_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan tail h (next last) End Time).
Qed.
