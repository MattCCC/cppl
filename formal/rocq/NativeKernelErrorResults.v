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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

#[local] Opaque source_loop checker_loop reported release_terms free_cell exit_policy term_pair
  enc_expression subtract_rows charge explains_refusal.


Theorem error_results : forall E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final,
  error_receipt E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final ->
  exists steps F pre view s w how,
    Forall (routed F) steps /\ walk_result E a c b d h u R D steps pre view how /\
    serial final = serial heap + total_charge (row_charge F) steps /\
    let j := after_clock how (next pre) in let k := after_clock how (next view) in
    let left := reported E E sc env x y (release_terms a) (source_loop E a b steps) in
    let right := reported E F sc env x y (free_cell c) (checker_loop E F c d h) in
    ((phase x y how = Some site /\ text_request E j site = None /\ text_request F k site = None /\
      ends left (State M n) (Returned s (Some (rejection site))) /\
      ends right (State V m) (Returned w (Some (rejection site)))) \/
     (exists e, only_allocation e /\
       ends left (State M n) (Raised s e) /\ ends right (State V m) (Raised w e) /\
       ((phase x y how = Some site /\ text_request E j site = Some e /\
         text_request F k site = Some e /\ j < next s /\ k < next w) \/
        (how = Failed e /\ rejected_request E reserve steps e /\
         S (serial final) = serial heap + total_charge row_attempt steps)))).
Proof.
  intros * (steps & F & pre & view & s & w & how & Route & _ & Walk & Mode).
  exists steps,F,pre,view,s,w,how. split;[exact Route|]. split;[exact Walk|].
  destruct Mode as [(Phase & Align & Clock & Later & Left & Right & Log)|
    (e & Eq & Refused & Left & Right & Log)].
  - split;[exact (delivery_clock E initial opens heap reserve u tag f t steps a c b d h pre view Overflow s w trace final [] F Log Route)|].
    cbv zeta. rewrite Align in Right.
    pose proof (diagnostic_status E (after_clock how (next pre)) site) as Status.
    destruct (text_request E (after_clock how (next pre)) site) as [e|] eqn:Serve.
    + right. exists e. split;[exact Status|]. split;[exact Left|]. split;[exact Right|].
      left. exact (conj Phase (conj eq_refl (conj Align (conj Clock Later)))).
    + left. exact (conj Phase (conj eq_refl (conj Align (conj Left Right)))).
  - subst how. split;[exact (delivery_clock E initial opens heap reserve u tag f t steps a c b d h pre view (Failed e) s w trace final [] F Log Route)|].
    right. exists e. split;[exact (proj1 Refused)|]. split;[exact Left|]. split;[exact Right|].
    right. split;[reflexivity|]. split;[exact Refused|].
    exact (denial_clock _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Log Walk).
Qed.

Theorem error_work : forall E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final,
  error_receipt E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final ->
  exists steps F, Forall (routed F) steps /\ length steps <= length D /\
    serial final = serial heap + total_charge (row_charge F) steps /\
    ((match site with
      | Constant => length steps = length D /\ rows_fit (subtract_rows D R)
      | Coefficient => 0 < length steps <= length D end) \/
     (exists e, rejected_request E reserve steps e /\
       S (serial final) = serial heap + total_charge row_attempt steps)).
Proof.
  intros * (steps & F & pre & view & s & w & how & Route & _ & Walk & Mode).
  exists steps,F. split;[exact Route|]. split;[exact (proj1 (walk_limit _ _ _ _ _ _ _ _ _ _ _ _ _ Walk))|].
  destruct Mode as [(Phase & _ & _ & _ & _ & _ & Log)|(e & Eq & Refused & _ & _ & Log)].
  - split;[exact (delivery_clock E initial opens heap reserve u tag f t steps a c b d h pre view Overflow s w trace final [] F Log Route)|].
    left. pose proof (reporting_work E a c b d h u R D steps pre view how x y site Walk Phase) as Work.
    destruct site;exact (proj2 Work).
  - subst how. split;[exact (delivery_clock E initial opens heap reserve u tag f t steps a c b d h pre view (Failed e) s w trace final [] F Log Route)|].
    right. exists e. split;[exact Refused|].
    exact (denial_clock _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Log Walk).
Qed.
