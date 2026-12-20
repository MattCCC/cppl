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
From CppL Require Import NativeKernelSettledSeries.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The caller can supply a different interpreter depth at each attempt.
   Each replay sees the events of its predecessors, including failed copies. *)
Theorem replay_successes : forall E low under args ids data p q M n a b im extra R x l D y r t u
  sc env s os last, attempts E (RLoc p) (RLoc q) s os last ->
  Forall success_reply os -> forall log h, audit_events log = Some h ->
  observe_pair E low under args log ids data (memory s) (next s) p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  exists trace final, settled_series E im extra sc env M n a b t u R D x y r s os h trace final.
Proof.
  intros * Run. induction Run as [s|s depth o rest last Done More IH];
    intros All log h Log Scan.
  - exists [],h. constructor.
  - apply Forall_cons_iff in All as [[returned [payload Eq]] Good]. subst o.
    destruct s as [V m]. cbn [memory next] in Scan. cbn [exit_state] in IH.
    destruct (settled_exists E low under args log ids data V m p q M n a b im extra R x l D y r t u
      Scan depth returned payload Done h sc env Log) as (first & mid & Call).
    pose proof (proj1 (settled_scope E im extra sc env M n a b t u V m R D x y r payload
      h first mid Call (audited_arena _ _ Log))) as Scope.
    assert (NextLog : audit_events (log ++ first) = Some mid).
    { unfold audit_events in *. rewrite replay_append,Log. exact (proj1 (proj2 Scope)). }
    destruct (observed_success E low under args log ids data V m p q M n a b im extra R x l D y r t u
      Scan depth returned payload Done) as (Keep & Later & _).
    pose proof (proj2 (observation_no_leak _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan
      _ _ _ _ _ Log Scope Later) eq_refl) as Again.
    rewrite <- Keep in Again.
    destruct (IH Good (log ++ first) mid NextLog Again) as (tail & final & Rest).
    exists (first ++ tail),final.
    exact (MoreSettled E im extra sc env M n a b t u R D x y r (State V m) returned payload rest
      h first mid tail final Call Rest).
Qed.

Theorem series_restores : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall sc env h os trace final, audit_events log = Some h ->
  settled_series E im extra sc env M n a b t u R D x y r (State V m) os h trace final ->
  audit_events (log ++ trace) = Some final /\ active final = active h /\
  (forall k, m <= k -> observe_pair E low under args (log ++ trace) ids data V k p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u)))).
Proof.
  intros * Scan * Log Run.
  pose proof (proj1 (series_scope E im extra sc env M n a b t u R D x y r (State V m)
    os h trace final Run (audited_arena _ _ Log))) as Scope.
  split.
  - unfold audit_events in *. rewrite replay_append,Log. exact (proj1 (proj2 Scope)).
  - split.
    + exact (no_local_blocks _ _ (proj2 (proj2 Scope))).
    + intros k Later. exact (proj2 (observation_no_leak _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan
        _ _ _ _ _ Log Scope Later) eq_refl).
Qed.
