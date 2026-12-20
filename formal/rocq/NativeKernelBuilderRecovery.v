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
From CppL Require Import NativeKernelCopyRetries.
From CppL Require Import NativeKernelRetryLog.
From CppL Require Import NativeKernelRetryProgress NativeKernelObservedRecovery.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem observed_retry_choice : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h cutoff budget, audit_events log = Some h ->
  space_for E (inventory h) (length (cells t)) ->
  available_after E cutoff -> cutoff <= n + 2 * budget ->
  exists tries last trace final,
    copy_failures E h M a t n tries last /\ length tries <= budget /\
    retry_log E h t n tries = Some (trace,final) /\
    audit_events (log ++ trace) = Some final /\ active final = active h /\
    observe_pair E low under args (log ++ trace) ids data V m p q M last a b =
      Some (im,extra,(((R,x),l),((D,y),r),(t,u))) /\
    succeeds_from E final M a t last.
Proof.
  intros * Scan * Log Space Service Time.
  pose proof (observed_retry_source E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as Source.
  pose proof (audited_arena _ _ Log) as Ok.
  destruct (retry_eventual E h M a t R cutoff Ok Space Service budget n Source Time)
    as (tries & last & Run & Size & Pass).
  destruct (retry_replay E h M a t R n tries last Run Source h eq_refl Ok)
    as (trace & final & Replay & _).
  destruct (observed_recovery E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ _ _ Log Run Replay)
    as (After & Same & Later).
  exists tries,last,trace,final. split;[exact Run|]. split;[exact Size|].
  split;[exact Replay|]. split;[exact After|]. split;[exact Same|].
  split;[exact (Later m (le_n _))|].
  unfold succeeds_from. rewrite (proj1 (restored_plan E h final last t a Same)). exact Pass.
Qed.

Theorem observed_saturation : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h, audit_events log = Some h ->
  ~ space_for E (inventory h) (length (cells t)) ->
  forall count, exists tries last trace final,
    copy_failures E h M a t n tries last /\ length tries = count /\
    retry_log E h t n tries = Some (trace,final) /\
    audit_events (log ++ trace) = Some final /\ active final = active h /\
    observe_pair E low under args (log ++ trace) ids data V m p q M last a b =
      Some (im,extra,(((R,x),l),((D,y),r),(t,u))) /\
    ~ succeeds_from E final M a t last.
Proof.
  intros * Scan h Log Short count.
  pose proof (observed_retry_source E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as Source.
  pose proof (audited_arena _ _ Log) as Ok.
  destruct (retry_exhausted E h M a t R Ok Short count n Source)
    as (tries & last & Run & Size & Fail).
  destruct (retry_replay E h M a t R n tries last Run Source h eq_refl Ok)
    as (trace & final & Replay & _).
  destruct (observed_recovery E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ _ _ _ _ Log Run Replay)
    as (After & Same & Later).
  exists tries,last,trace,final. split;[exact Run|]. split;[exact Size|].
  split;[exact Replay|]. split;[exact After|]. split;[exact Same|].
  split;[exact (Later m (le_n _))|].
  unfold succeeds_from. rewrite (proj1 (restored_plan E h final last t a Same)). exact Fail.
Qed.

Theorem builder_after_retries : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall depth returned payload,
  builder_subtract E (RLoc p) (RLoc q) depth (State V m) =
    Some (Returned returned (expression_success payload)) ->
  forall h cutoff budget sc env, audit_events log = Some h ->
  space_for E (inventory h) (length (cells t)) ->
  available_after E cutoff -> cutoff <= n + 2 * budget ->
  exists tries last trace final d s z t' ps,
    copy_failures E h M a t n tries last /\ length tries <= budget /\
    retry_log E h t n tries = Some (trace,final) /\
    audit_events (log ++ trace) = Some final /\ active final = active h /\
    planned_local E final last t a d (State M last) = Some (Returned s z) /\
    copy_local E a d (State M last) = Some (Returned s z) /\
    next s = last + 9 * length R + 2 /\
    z = RVal (VObj s_table [(s_root,owner_of t')]) /\
    copy_of t t' /\ rows t' = enc_terms R /\ NoDup (preorder t') /\
    place_nodes E (inventory final) (length R) = Some ps /\ physical E (inventory final) ps /\
    nested_witness E low under args (log ++ trace) ids data im extra final
      sc env last b u V m R D x y r t' s ps payload.
Proof.
  intros * Scan * Success * Log Space Service Time.
  destruct (observed_retry_choice E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan
    h cutoff budget Log Space Service Time)
    as (tries & last & trace & final & Run & Size & Replay & After & Same & Later & d & s & z & Pass).
  destruct (observed_constructor_time E low under args (log ++ trace) ids data V m p q M last a b im extra R x l D y r t u
    Later final d s z After Pass) as (Clock & Actual & _).
  destruct (observed_constructor_agreement E low under args (log ++ trace) ids data V m p q M last a b im extra R x l D y r t u Later
    depth returned payload Success final d s z sc env After Pass) as (t' & ps & Witness).
  exists tries,last,trace,final,d,s,z,t',ps.
  exact (conj Run (conj Size (conj Replay (conj After (conj Same
    (conj Pass (conj Actual (conj Clock Witness)))))))).
Qed.
