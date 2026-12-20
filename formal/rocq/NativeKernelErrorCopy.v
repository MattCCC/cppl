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
From CppL Require Import NativeKernelRejectedWalk.
From CppL Require Import NativeKernelErrorReceipt.
From CppL Require Import NativeKernelErrorDelivery.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition error_copy E initial reserve sc env
    n f b d h u V m R D x y t s ps site trace final :=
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
    error_receipt E initial opens heap reserve
      tag loc t sc env k m b d h u (memory start) (S k) (memory checker) (S m) R D x y site trace final.

Theorem account_error_copy : forall E low under owners log ids data im extra initial reserve sc env
    n f b d h u V m R D x y t s ps site,
  increasing R -> increasing D -> predict_site R D x y = Some site ->
  rows t = enc_terms R -> place_nodes E (inventory initial) (length R) = Some ps ->
  accounted_copy E low under owners log ids data im extra initial reserve sc env
    n f b d h u V m R D x y t s ->
  exists trace final, error_copy E initial reserve sc env n f b d h u V m R D x y t s ps site trace final /\
    caller_account E low under owners log ids data im extra initial trace final [] /\
    run_limit initial trace final [] R D /\ active final = active initial /\
    recorded_image E low under owners (log ++ trace) ids data = Some (im,extra).
Proof.
  intros * I J Predict Rows Plan Paid.
  unfold accounted_copy in Paid. rewrite (copied_count _ _ Rows),Plan in Paid.
  destruct Paid as (heap & Copy & Clock & Addresses & Safe & Pair & Account).
  destruct (account_error E low under owners log ids data im extra initial
    (clone_grants E (serial initial) t ps) heap reserve
    (number_cells (serial initial) (preorder t)) (clone_locations E n f t ps) t sc env
    (next s) m b d h u _ _ _ _ R D x y site I J Predict Account)
    as (trace & final & Receipt & Rest).
  exists trace,final. split;[|exact Rest]. exists heap.
  split;[exact Copy|]. split;[rewrite (copied_count _ _ Rows);exact Clock|].
  exact (conj Addresses (conj Safe (conj Pair Receipt))).
Qed.

Theorem error_copy_scope : forall E initial reserve sc env n f b d h u V m R D x y t s ps site trace final,
  error_copy E initial reserve sc env n f b d h u V m R D x y t s ps site trace final ->
  arena_ok initial -> scoped_run initial trace final [].
Proof.
  intros * (heap & Copy & _ & _ & _ & _ & Receipt) Ok.
  exact (error_scope E initial (clone_grants E (serial initial) t ps) heap reserve
      (number_cells (serial initial) (preorder t)) (clone_locations E n f t ps) t sc env
      (next s) m b d h u _ _ _ _ R D x y site trace final Receipt Ok Copy).
Qed.

Theorem error_copy_charges : forall E initial reserve sc env n f b d h u V m R D x y t s ps site trace final,
  error_copy E initial reserve sc env n f b d h u V m R D x y t s ps site trace final ->
  rows t = enc_terms R ->
  serial initial + length R <= serial final <= serial initial + length R + length D /\
  exists steps F, Forall (routed F) steps /\ length steps <= length D /\
    serial final = serial initial + length R + total_charge (row_charge F) steps.
Proof.
  intros * (heap & Copy & Clock & _ & _ & _ & Receipt) Rows.
  destruct (error_cost E initial (clone_grants E (serial initial) t ps) heap reserve
      (number_cells (serial initial) (preorder t)) (clone_locations E n f t ps) t sc env
      (next s) m b d h u _ _ _ _ R D x y site trace final Receipt)
    as (Bounds & steps & F & Routes & Size & Count).
  rewrite (copied_count _ _ Rows) in Clock. rewrite Clock in Bounds,Count.
  split;[exact Bounds|]. exists steps,F. exact (conj Routes (conj Size Count)).
Qed.
