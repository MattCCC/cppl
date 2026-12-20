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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition nested_witness E low under args log ids data im extra heap sc env n b u V m R D x y r t' s ps payload :=
  witnessed_copy E low under (owners_of V args) log ids data im extra heap (outside_table im r D extra)
    sc env n (nested_mapping im r D u) b m 0 u (memory (install_map V m u)) (S m)
    R D x y t' s ps payload.

Definition witnessed_attempt E low under args log ids data im extra heap sc env M n a b t u V m R D x y r payload :=
  wp (copy_local E a)
    (fun s z => exists t',
      z = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      NoDup (preorder t') /\
      nested_account E low under args log ids data im extra heap sc env n b u V m R D x y r t' s /\
      forall ps, place_nodes E (inventory heap) (length R) = Some ps ->
        nested_witness E low under args log ids data im extra heap sc env n b u V m R D x y r t' s ps payload)
    (fun s e => memory s = M /\ only_allocation e) (State M n).

Theorem observed_attempt : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall depth returned payload,
  builder_subtract E (RLoc p) (RLoc q) depth (State V m) =
    Some (Returned returned (expression_success payload)) ->
  forall heap sc env, audit_events log = Some heap ->
  witnessed_attempt E low under args log ids data im extra heap sc env M n a b t u V m R D x y r payload.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan depth returned payload Run heap sc env Log.
  destruct (observed_success E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ Run) as (_ & _ & Value & Fit & _).
  destruct (observed_ranges E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as (I & _ & _ & J & _).
  unfold witnessed_attempt.
  eapply wp_mono;[exact (observed_copy E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan heap sc env Log)| |].
  - intros s z (t' & Ret & Tree & Rows & Unique & Paid).
    exists t'. split;[exact Ret|]. split;[exact Tree|]. split;[exact Rows|]. split;[exact Unique|].
    split;[exact Paid|]. intros ps Plan.
    exact (copy_agreement E low under (owners_of V args) log ids data im extra heap
      (outside_table im r D extra) sc env n (nested_mapping im r D u) b m 0 u
      (memory (install_map V m u)) (S m) R D x y t' s ps payload I J Fit Value Rows Plan Paid).
  - intros s e Bad. exact Bad.
Qed.

Theorem observed_launch : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall depth returned payload,
  builder_subtract E (RLoc p) (RLoc q) depth (State V m) =
    Some (Returned returned (expression_success payload)) ->
  forall sc env, exists heap,
    audit_events log = Some heap /\
    arena_capacity E heap (length R) /\
    place_nodes E (allocations im ++ map snd extra) (length R) =
      place_nodes E (inventory heap) (length R) /\
    witnessed_attempt E low under args log ids data im extra heap sc env M n a b t u V m R D x y r payload.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan depth returned payload Run sc env.
  destruct (observation_arena _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan)
    as (heap & Log & _ & Layout).
  exists heap. split;[exact Log|]. split;[exact (capacity_exact E _ _ Log _)|].
  split;[exact (packing_permutation _ E _ _ Layout)|].
  exact (observed_attempt E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ Run _ sc env Log).
Qed.
