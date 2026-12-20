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
From CppL Require Import NativeKernelErrorCopy NativeKernelErrorResults.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The predicted value classifies the arithmetic. Allocation may stop
   a replay before a value is produced, including during diagnostics. *)
Inductive arithmetic_replay E im extra sc env M n a b t u V m R D x y r :
    arena -> list allocation_action -> arena -> Prop :=
| InterruptedCopy : forall h d s e count j,
    planned_local E h n t a d (State M n) = Some (Raised s e) ->
    memory s = M -> only_allocation e -> refused_copy E h n t (next s) e ->
    predict_copy E h n t = CopyStops count j e -> count < length R ->
    arithmetic_replay E im extra sc env M n a b t u V m R D x y r
      h (refusal_events E h t count) (after_refusal h count)
| ReplayedCopy : forall h d s t' ps trace final,
    planned_local E h n t a d (State M n) = Some (Returned s (RVal (VObj s_table [(s_root,owner_of t')]))) ->
    copy_local E a d (State M n) = Some (Returned s (RVal (VObj s_table [(s_root,owner_of t')]))) ->
    copy_of t t' -> rows t' = enc_terms R -> NoDup (preorder t') ->
    place_nodes E (inventory h) (length R) = Some ps -> physical E (inventory h) ps ->
    (match predict_site R D x y with
    | Some site =>
        error_copy E h (outside_table im r D extra) sc env n (nested_mapping im r D u)
      b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ps site trace final
    | None =>
        exists steps heap local order,
          copy_receipt E h (outside_table im r D extra) sc env n (nested_mapping im r D u)
      b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ps
            (enc_expression (subtract_rows D R) (x-y)) steps heap local /\
          Permutation local order /\ trace = steps ++ relinquish order /\
          final = Arena (serial heap) (active h)
    end) ->
    arithmetic_replay E im extra sc env M n a b t u V m R D x y r h trace final.

Theorem replay_arithmetic : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h sc env, audit_events log = Some h ->
  exists trace final, arithmetic_replay E im extra sc env M n a b t u V m R D x y r h trace final.
Proof.
  intros * Scan h sc env Log.
  destruct (observed_constructor E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan h Log)
    as ([s z|s e| |] & [d Done] & Post);try contradiction.
  - specialize (Done d (le_n _)).
    destruct (observed_constructor_time E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ _ Log Done)
      as (_ & Copy & ps & Plan & Blocks).
    pose proof (observed_copy E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan h sc env Log) as Attempt.
    destruct (local_copy_at _ _ _ _ _ Attempt _ _ Copy) as
      (t' & Result & Tree & Rows & Unique & Paid). subst z.
    destruct (observed_ranges E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan)
      as (I & FR & _ & J & FD & _).
    destruct (predict_site R D x y) as [site|] eqn:Predict.
    + destruct (account_error_copy E low under (owners_of V args) log ids data im extra h
        (outside_table im r D extra) sc env n (nested_mapping im r D u) b m 0 u
        (memory (install_map V m u)) (S m) R D x y t' s ps site I J Predict Rows Plan Paid)
        as (trace & final & Receipt & _).
      exists trace,final.
      apply (ReplayedCopy E im extra sc env M n a b t u V m R D x y r h d s t' ps trace final
        Done Copy Tree Rows Unique Plan Blocks). rewrite Predict. exact Receipt.
    + pose proof (proj1 (diagnose_success R D x y I J FR FD) Predict) as Fit.
      pose proof (copy_agreement E low under (owners_of V args) log ids data im extra h
        (outside_table im r D extra) sc env n (nested_mapping im r D u) b m 0 u
        (memory (install_map V m u)) (S m) R D x y t' s ps _ I J Fit eq_refl Rows Plan Paid) as Witness.
      destruct (copy_has_receipt E low under (owners_of V args) log ids data im extra h
        (outside_table im r D extra) sc env n (nested_mapping im r D u) b m 0 u
        (memory (install_map V m u)) (S m) R D x y t' s ps _ Witness)
        as (trace & final & local & Receipt).
      exists (trace ++ relinquish local),(Arena (serial final) (active h)).
      apply (ReplayedCopy E im extra sc env M n a b t u V m R D x y r h d s t' ps _ _
        Done Copy Tree Rows Unique Plan Blocks). rewrite Predict.
      exists trace,final,local,local.
      exact (conj Receipt (conj (Permutation_refl _) (conj eq_refl eq_refl))).
  - destruct Post as (Keep & Class & Abort & count & j & Price & Short & _).
    exists (refusal_events E h t count),(after_refusal h count).
    exact (InterruptedCopy E im extra sc env M n a b t u V m R D x y r h d s e count j
      (Done d (le_n _)) Keep Class Abort Price Short).
Qed.
