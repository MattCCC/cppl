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
From CppL Require Import NativeKernelSettledHistory.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The bound is independent of the length of the series. Both caller
   tables are still readable at every cut, including inside the cleanup. *)
Theorem series_inside : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall sc env h os trace final, audit_events log = Some h ->
  settled_series E im extra sc env M n a b t u R D x y r (State V m) os h trace final ->
  forall prefix suffix k, trace = prefix ++ suffix -> m <= k ->
  exists mid newer,
    audit_events (log ++ prefix) = Some mid /\
    active mid = newer ++ active h /\
    observe_pair E low under args (log ++ prefix) ids data V k p q M n a b =
      Some (im,newer ++ extra,(((R,x),l),((D,y),r),(t,u))) /\
    table_snapshot mid ids im (newer ++ extra) l R t /\
    table_snapshot mid ids im (newer ++ extra) r D u /\
    length newer <= length R + length D.
Proof.
  intros * Scan * Log Run prefix suffix k Cut Time.
  pose proof (audited_arena _ _ Log) as Ok.
  destruct (series_scope E im extra sc env M n a b t u R D x y r (State V m)
    os h trace final Run Ok) as (_ & Peak & _).
  destruct (Peak prefix suffix Cut) as (mid & local & Step & Own & Small).
  assert (Part : scoped_run h prefix mid local) by exact (conj Ok (conj Step Own)).
  destruct (observation_reserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan
    _ _ _ _ _ Log Part Time) as (newer & Same & P & Next).
  assert (Before : audit_events (log ++ prefix) = Some mid).
  { unfold audit_events in *. rewrite replay_append,Log. exact Step. }
  destruct (observed_snapshots E low under args (log ++ prefix) ids data V k p q M n a b im
    (newer ++ extra) R x l D y r t u Next _ Before) as [Left Right].
  exists mid,newer. rewrite <- (Permutation_length P).
  exact (conj Before (conj Same (conj Next (conj Left (conj Right Small))))).
Qed.

Theorem builder_ledger : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall os last h sc env, attempts E (RLoc p) (RLoc q) (State V m) os last ->
  Forall success_reply os -> audit_events log = Some h ->
  exists trace final,
    settled_series E im extra sc env M n a b t u R D x y r (State V m) os h trace final /\
    Forall (decoded_exit E R D x y) os /\ memory last = V /\
    audit_events (log ++ trace) = Some final /\ active final = active h /\
    observe_pair E low under args (log ++ trace) ids data (memory last) (next last) p q M n a b =
      Some (im,extra,(((R,x),l),((D,y),r),(t,u))) /\
    length trace = 2 * (serial final - serial h) /\
    length trace <= 2 * (length os * (length R + length D)) /\
    length (issued trace) = serial final - serial h /\
    NoDup (issued trace) /\ Forall (retired final) (issued trace).
Proof.
  intros * Scan * Attempts All Log.
  destruct (replay_successes E low under args ids data p q M n a b im extra R x l D y r t u
    sc env (State V m) os last Attempts All _ _ Log Scan) as (trace & final & Run).
  destruct (observed_retries E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan os last Attempts)
    as (Good & Keep & Later & _).
  destruct (series_restores E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan sc env h os trace final Log Run)
    as (Replay & Live & Read).
  exists trace,final. split;[exact Run|]. split;[exact Good|]. split;[exact Keep|].
  split;[exact Replay|]. split;[exact Live|]. split.
  - rewrite Keep. exact (Read _ (proj1 Later)).
  - exact (series_cost E im extra sc env M n a b t u R D x y r (State V m) os h trace final
      Run (audited_arena _ _ Log)).
Qed.
