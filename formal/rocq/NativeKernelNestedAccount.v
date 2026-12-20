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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Reserve both the unselected lifetimes and every other field in the
   selected image. The donor map is local to the checker replay. *)
Theorem observed_donor : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  let f := nested_mapping im r D u in
  let donor := memory (install_map V m u) in
  below (S m) donor /\
  table_rep E (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less b m None 0 u
    (State M n) (State donor (S m)).
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan f donor.
  apply observation_exact in Scan as [Image Check].
  apply check_nested_exact in Check as (Live & Read & L & H & Ready & Bound & T & Rows & U & Donor & Own).
  apply read_nested_exact in L as (Get & I & At). apply read_nested_exact in H as (Get' & J & At').
  destruct (local_donor _ _ _ _ (stacked_below _ _ Live) Donor) as [More Map].
  split;[exact More|].
  exact (proj1 (nested_table E low under V args im q r D y u M n b m 0 donor (S m)
    Read Get' At' Ready U Bound Donor Map)).
Qed.

Theorem observed_inventory : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall heap, audit_events log = Some heap ->
  let f := nested_mapping im r D u in
  let bs := map f (cells u) ++ outside_table im r D extra in
  Permutation bs (inventory heap) /\ disjoint bs.
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan heap Trace f bs.
  destruct (observed_snapshots E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ Trace) as [_ Right].
  pose proof (snapshot_blocks _ _ _ _ _ _ _ Right) as Parts.
  split;[exact Parts|].
  exact (disjoint_transport _ _ (proj2 (proj2 (audited_arena _ _ Trace))) (Permutation_sym Parts)).
Qed.

Definition nested_account E low under args log ids data im extra heap sc env n b u V m R D x y r t' s :=
  accounted_copy E low under (owners_of V args) log ids data im extra heap (outside_table im r D extra)
    sc env n (nested_mapping im r D u) b m 0 u (memory (install_map V m u)) (S m) R D x y t' s.

Theorem observed_copy : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall heap sc env, audit_events log = Some heap ->
  wp (copy_local E a)
    (fun s z => exists t',
      z = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      NoDup (preorder t') /\
      nested_account E low under args log ids data im extra heap sc env n b u V m R D x y r t' s)
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan heap sc env Trace.
  destruct (observed_donor E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as [More Rep].
  destruct (observed_inventory E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ Trace) as [Parts _].
  destruct (observed_ranges E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as (_ & Fit & X & _ & Good & Y).
  destruct (observation_trees E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as (_ & T & Rows & _ & Donor & _).
  apply observation_exact in Scan as [Image _].
  pose (reserve := outside_table im r D extra).
  pose (f := nested_mapping im r D u).
  pose (H := memory (install_map V m u)).
  eapply wp_mono;[exact (copy_with_log heap E reserve sc env f M n a b t u m 0 H (S m) R D x y
    T Rep (audited_arena _ _ Trace) Parts More Rows Fit Donor Good X Y)| |].
  - intros s z (t' & Ret & Tree & New & Unique & Booking & Result).
    exists t'. split;[exact Ret|]. split;[exact Tree|]. split;[exact New|]. split;[exact Unique|].
    pose proof (charge_copy E heap reserve sc env n f b m 0 u H (S m) R D x y t' s
      Parts Booking Result More New Fit Donor Good X Y) as Paid.
    exact (account_copy E low under _ log ids data im extra heap reserve sc env n f b m 0 u H (S m)
      R D x y t' s Image Trace New Paid).
  - intros s e Bad. exact Bad.
Qed.
