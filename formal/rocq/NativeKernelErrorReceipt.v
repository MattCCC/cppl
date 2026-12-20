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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The delivery and the ledger refer to the same loop. A rejected
   allocation may prevent either reaching or constructing the report. *)
Definition error_receipt E initial opens heap reserve tag f t sc env
    a c b d h u M n V m R D x y site trace final :=
  exists steps F pre view s w how,
    Forall (routed F) steps /\
    (forall i step, nth_error steps i = Some step -> charge E reserve a c b d h u i step) /\
    walk_result E a c b d h u R D steps pre view how /\
    let j := after_clock how (next pre) in let k := after_clock how (next view) in
    let left := reported E E sc env x y (release_terms a) (source_loop E a b steps) in
    let right := reported E F sc env x y (free_cell c) (checker_loop E F c d h) in
    let end_log := fun why =>
      delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view why s w
        trace final [] in
    ((phase x y how = Some site /\ text_request F k site = text_request E j site /\
      j < next s /\ k < next w /\
      ends left (State M n) (reported_exit s site (text_request E j site)) /\
      ends right (State V m) (reported_exit w site (text_request F k site)) /\ end_log Overflow) \/
     (exists e, how = Failed e /\ rejected_request E reserve steps e /\
      ends left (State M n) (Raised s e) /\ ends right (State V m) (Raised w e) /\
      end_log (Failed e))).

#[local] Opaque source_loop checker_loop reported release_terms free_cell exit_policy term_pair
  enc_expression subtract_rows charge explains_refusal.

Theorem account_error : forall E low under owners log ids data im extra initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site,
  increasing R -> increasing D -> predict_site R D x y = Some site ->
  accounted_pair E low under owners log ids data im extra initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y ->
  exists trace final,
    error_receipt E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y site trace final /\
    caller_account E low under owners log ids data im extra initial trace final [] /\
    run_limit initial trace final [] R D /\ active final = active initial /\
    recorded_image E low under owners (log ++ trace) ids data = Some (im,extra).
Proof.
  intros * Left Right Predict (steps & pre & view & how & s & w & Ledger & _ & _ &
    Routes & Align & (z & _ & Plan) & Walk & _ & _ & Clock & Source & Checker & _).
  destruct Ledger as (trace & final & local & Log & Caller & Limit & Status).
  pose proof (charged_steps _ _ _ _ _ _ _ _ _ _ _ Plan) as Charges.
  destruct (rejected_walk E reserve a c b d h u R D steps pre view how x y _ _ site
    Left Right Predict Plan Walk) as [[Show End]|(e & FailedAt & Refused)].
  - rewrite End in Log,Status. destruct Status as (-> & Same & Image).
    exists trace,final. split;[|exact (conj Caller (conj Limit (conj Same Image)))].
    exists steps,(exit_policy E steps (after_clock how (next view)) (after_clock how (next pre)) x y how),
      pre,view,s,w,how.
    split;[exact Routes|]. split;[exact Charges|]. split;[exact Walk|]. left.
    specialize (Align _ Show). specialize (Clock ltac:(rewrite Show;discriminate)).
    split;[exact Show|]. split;[exact Align|]. split;[exact (proj1 Clock)|].
    split;[exact (proj2 Clock)|]. rewrite Align.
    rewrite (offered_report E _ _ _ _ s _ Show) in Source.
    rewrite (offered_report E _ _ _ _ w _ Show) in Checker.
    exact (conj Source (conj Checker Log)).
  - subst how. destruct Status as (-> & Same & Image).
    exists trace,final. split;[|exact (conj Caller (conj Limit (conj Same Image)))].
    exists steps,(exit_policy E steps (after_clock (Failed e) (next view))
      (after_clock (Failed e) (next pre)) x y (Failed e)),pre,view,s,w,(Failed e).
    split;[exact Routes|]. split;[exact Charges|]. split;[exact Walk|]. right.
    exists e. exact (conj eq_refl (conj Refused (conj Source (conj Checker Log)))).
Qed.
