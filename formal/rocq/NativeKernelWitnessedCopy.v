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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition witnessed_copy E low under owners log ids data im extra initial reserve sc env
    n f b d h u V m R D x y t s ps payload :=
  let loc := clone_locations E n f t ps in
  let tag := number_cells (serial initial) (preorder t) in
  let opens := clone_grants E (serial initial) t ps in
  let k := next s in let start := install_tree (memory s) k t in
  let checker := install_map V m t in
  exists heap,
    replay_events initial opens = Some heap /\
    serial heap = serial initial + length (cells t) /\
    map (addresses (cells t) ps) (cells t) = ps /\
    disjoint (map loc (cells t ++ cells u) ++ reserve) /\
    term_pair E loc k m b d 0 h t u start checker /\
    witnessed_runs E low under owners log ids data im extra initial opens heap reserve
      tag loc t sc env k m b d h u (memory start) (S k) (memory checker) (S m) R D x y payload.

Theorem copy_agreement : forall E low under owners log ids data im extra initial reserve sc env
    n f b d h u V m R D x y t s ps payload,
  increasing R -> increasing D -> difference_fits R D x y ->
  payload = enc_expression (subtract_rows D R) (x-y) ->
  rows t = enc_terms R -> place_nodes E (inventory initial) (length R) = Some ps ->
  accounted_copy E low under owners log ids data im extra initial reserve sc env
    n f b d h u V m R D x y t s ->
  witnessed_copy E low under owners log ids data im extra initial reserve sc env
    n f b d h u V m R D x y t s ps payload.
Proof.
  intros * I J Good Value Rows Plan Paid.
  unfold accounted_copy in Paid. rewrite (copied_count _ _ Rows),Plan in Paid.
  destruct Paid as (heap & Copy & Clock & Addresses & Safe & Pair & Account).
  exists heap. split;[exact Copy|]. split;[rewrite (copied_count _ _ Rows);exact Clock|].
  split;[exact Addresses|]. split;[exact Safe|]. split;[exact Pair|].
  exact (fitting_account E low under owners log ids data im extra initial
    (clone_grants E (serial initial) t ps) heap reserve
    (number_cells (serial initial) (preorder t)) (clone_locations E n f t ps) t sc env
    (next s) m b d h u _ _ _ _ R D x y payload I J Good Value Account).
Qed.

Theorem copy_comparison : forall E low under owners log ids data im extra initial reserve sc env
    n f b d h u V m R D x y t s ps payload,
  witnessed_copy E low under owners log ids data im extra initial reserve sc env
    n f b d h u V m R D x y t s ps payload ->
  let k := next s in let start := install_tree (memory s) k t in let checker := install_map V m t in
  matching_runs E reserve sc env k m b d h u (memory start) (S k) (memory checker) (S m) R D x y payload.
Proof.
  intros * (heap & _ & _ & _ & _ & _ & Runs).
  exact (witnessed_comparison E low under owners log ids data im extra initial
    (clone_grants E (serial initial) t ps) heap reserve
    (number_cells (serial initial) (preorder t)) (clone_locations E n f t ps) t sc env
    (next s) m b d h u _ _ _ _ R D x y payload Runs).
Qed.
