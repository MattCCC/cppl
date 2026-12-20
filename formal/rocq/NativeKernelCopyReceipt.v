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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition copy_receipt E initial reserve sc env
    n f b d h u V m R D x y t s ps payload trace final local :=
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
    loop_receipt E initial opens heap reserve
      tag loc t sc env k m b d h u (memory start) (S k) (memory checker) (S m) R D x y payload trace final local.

Theorem copy_has_receipt : forall E low under owners log ids data im extra initial reserve sc env
    n f b d h u V m R D x y t s ps payload,
  witnessed_copy E low under owners log ids data im extra initial reserve sc env
    n f b d h u V m R D x y t s ps payload ->
  exists trace final local, copy_receipt E initial reserve sc env n f b d h u V m R D x y t s ps payload
    trace final local.
Proof.
  intros * (heap & Copy & Clock & Addresses & Safe & Pair & Run).
  destruct (witnessed_receipt E low under owners log ids data im extra initial (clone_grants E (serial initial) t ps) heap reserve
    (number_cells (serial initial) (preorder t)) (clone_locations E n f t ps) t sc env
    (next s) m b d h u _ _ _ _ R D x y payload Run)
    as (trace & final & local & Receipt).
  exists trace,final,local,heap.
  exact (conj Copy (conj Clock (conj Addresses (conj Safe (conj Pair Receipt))))).
Qed.

Theorem copy_scope : forall E initial reserve sc env n f b d h u V m R D x y t s ps payload trace final local,
  copy_receipt E initial reserve sc env n f b d h u V m R D x y t s ps payload
    trace final local ->
  arena_ok initial -> scoped_run initial trace final local.
Proof.
  intros * (heap & Copy & _ & _ & _ & _ & Receipt) Ok.
  exact (receipt_scope E initial (clone_grants E (serial initial) t ps) heap reserve
    (number_cells (serial initial) (preorder t)) (clone_locations E n f t ps) t sc env
    (next s) m b d h u _ _ _ _ R D x y payload trace final local Receipt Ok Copy).
Qed.

Theorem copy_count : forall E initial reserve sc env n f b d h u V m R D x y t s ps payload trace final local,
  copy_receipt E initial reserve sc env n f b d h u V m R D x y t s ps payload
    trace final local ->
  rows t = enc_terms R ->
  serial initial + length R <= serial final <= serial initial + length R + length D /\
  (local = [] \/ length local = length (subtract_rows D R)).
Proof.
  intros * (heap & _ & Clock & _ & _ & _ & Receipt) Rows.
  destruct (receipt_count E initial (clone_grants E (serial initial) t ps) heap reserve
    (number_cells (serial initial) (preorder t)) (clone_locations E n f t ps) t sc env
    (next s) m b d h u _ _ _ _ R D x y payload trace final local Receipt) as [Budget Size].
  rewrite (copied_count _ _ Rows) in Clock. split;[lia|exact Size].
Qed.

Theorem copy_peak : forall E initial reserve sc env n f b d h u V m R D x y t s ps payload trace final local,
  copy_receipt E initial reserve sc env n f b d h u V m R D x y t s ps payload
    trace final local ->
  rows t = enc_terms R -> arena_ok initial ->
  run_limit initial trace final local R D.
Proof.
  intros E initial reserve sc env n f b d h u V m R D x y t s ps payload trace final local Run Rows Ok.
  pose proof (copy_scope E initial reserve sc env n f b d h u V m R D x y t s ps payload trace final local Run Ok) as Scoped.
  pose proof (proj1 (copy_count E initial reserve sc env n f b d h u V m R D x y t s ps payload trace final local Run Rows)) as Clock.
  split;[exact Clock|]. split;[pose proof (scoped_cost _ _ _ _ Scoped);lia|].
  intros prefix suffix Cut.
  destruct (scoped_prefix _ _ _ _ Scoped _ _ Cut) as (mid & held & [_ [Steps Own]] & Clocks & Limit).
  exists mid,held. split;[exact Steps|]. split;[exact Own|lia].
Qed.
