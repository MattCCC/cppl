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
From CppL Require Import NativeKernelArithmeticReplay NativeKernelCopyRetries NativeKernelObservedRecovery.
From CppL Require Import NativeKernelArithmeticScope NativeKernelDiagnosedAttempts.
From CppL Require Import NativeKernelReplayAttempts.
From CppL Require Import NativeKernelReplayCut.
From CppL Require Import NativeKernelReplayComplete NativeKernelReplayCharges.
From CppL Require Import NativeKernelReplayBoundaries NativeKernelReplayObservations NativeKernelAttemptUniqueness.
From CppL Require Import NativeKernelSourcePrediction NativeKernelSourceTransfer NativeKernelCapacityProbe NativeKernelCapacityMatch NativeKernelServicePartition NativeKernelOriginalGrants NativeKernelServiceLayout NativeKernelMissingPosition NativeKernelRecordedSource.
From CppL Require Import NativeKernelReplayOpening.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The unchanged service must back the entire successful prefix.
   On failure compare the first rejected clock and its exception.
   Unwinding may use different final clocks in the two interpreters. *)
Definition source_prefix E h M n a t events :=
  exists ps full d o, records_grants E h n t ps full /\
    copy_local E a d (State M n) = Some o /\
    match o with
    | Returned s z =>
        planned_local E h n t a d (State M n) = Some (Returned s z) /\
        exists tail, events = grant_nodes E (serial h) ps ++ tail
    | Raised s e =>
        memory s = M /\ events = node_cycle E (serial h) ps /\
        exists j, source_prediction E n t = CopyStops (length ps) j e /\
          predict_copy E h n t = CopyStops (length ps) j e /\ j < next s
    | _ => False
    end.

Theorem successful_prefix : forall E h M n a t R events d s z t' ps,
  retry_source M a t R n ->
  copy_local E a d (State M n) = Some (Returned s z) ->
  planned_local E h n t a d (State M n) = Some (Returned s z) ->
  rows t' = enc_terms R -> NoDup (preorder t') ->
  place_nodes E (inventory h) (length R) = Some ps -> physical E (inventory h) ps ->
  opens_with E h t' ps events -> source_prefix E h M n a t events.
Proof.
  intros * Table Copy Done Rows Unique Plan Safe Opening.
  pose proof (proj1 (source_at_depth E M n a t R Table d (Returned s z) Copy)) as Ready.
  destruct (opening_records E h n t R t' ps events Ready (proj1 (proj2 (proj2 Table)))
    Rows Unique Plan Safe Opening) as (positions & full & tail & Paid & _ & Eq).
  exists positions,full,d,(Returned s z). split;[exact Paid|]. split;[exact Copy|].
  split;[exact Done|]. now exists tail.
Qed.

Theorem interrupted_prefix : forall E h M n a t R count j e,
  arena_ok h -> retry_source M a t R n -> same_decision E h n t ->
  predict_copy E h n t = CopyStops count j e ->
  source_prefix E h M n a t (refusal_events E h t count).
Proof.
  intros * Ok Table Same Stop.
  pose proof (proj1 (service_charge_iff E h n t) Same) as Room.
  unfold same_decision in Same. rewrite Same in Stop.
  assert (Count : allocations_before_exit E n t = count).
  { unfold allocations_before_exit. now rewrite Stop. }
  rewrite Count in Room.
  destruct (slot_layout E h t Ok count Room) as (Size & Safe & full & Log & _).
  destruct (proj1 (source_raises_iff E M n a t R Table e)
    (ex_intro _ count (ex_intro _ j Stop))) as (d & s & Run).
  destruct (source_at_depth E M n a t R Table d (Raised s e) Run)
    as (Memory & _ & k & i & Guess & _ & _ & Clock & _).
  rewrite Stop in Guess. injection Guess as <- <-.
  exists (prefix_addresses E h t count),full,d,(Raised s e).
  split.
  - split;[exact (eq_trans Size (eq_sym Count))|]. exact (conj (proj2 Safe) Log).
  - split;[exact Run|]. split;[exact Memory|]. split;[reflexivity|].
    exists j. unfold prefix_addresses. rewrite Size,Same.
    exact (conj Stop (conj Stop (proj2 Clock))).
Qed.

Theorem source_prefix_iff : forall E im extra sc env M n a b t u V m R D x y r h events last,
  arithmetic_replay E im extra sc env M n a b t u V m R D x y r h events last -> arena_ok h -> retry_source M a t R n ->
  (source_prefix E h M n a t events <-> same_decision E h n t).
Proof.
  intros * Run Ok Table. split.
  - intros (ps & full & d & o & Recorded & _).
    apply (proj2 (service_layout_iff E h n t Ok)). now exists ps,full.
  - intros Same.
    destruct Run as [h d s e count j Done Keep Class Abort Price Short|
     h d s t' ps trace final Done Copy Tree Rows Unique Plan Blocks Form].
    + exact (interrupted_prefix E h M n a t R count j e Ok Table Same Price).
    + eapply (successful_prefix E h M n a t R trace d s _ t' ps Table Copy Done Rows Unique Plan Blocks).
      destruct (predict_site R D x y) as [site|] eqn:Forecast.
      * exact (diagnostic_opening E h (outside_table im r D extra) sc env n (nested_mapping im r D u)
      b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ps site trace final Form).
      * destruct Form as (steps & heap & local & order & Receipt & _ & -> & _).
        exact (successful_opening E h (outside_table im r D extra) sc env n (nested_mapping im r D u)
      b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ps _ steps heap local Receipt order).
Qed.
