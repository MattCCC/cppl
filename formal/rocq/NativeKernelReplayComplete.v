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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem replay_every_attempt : forall E low under args ids data p q M n a b im extra R x l D y r t u
  sc env s os last, attempts E (RLoc p) (RLoc q) s os last ->
  forall clocks log h, length clocks = length os -> Forall (fun k => n <= k) clocks ->
  audit_events log = Some h ->
  observe_pair E low under args log ids data (memory s) (next s) p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  exists batches final, replayed_attempts E im extra sc env M a b t u R D x y r p q s os last h clocks batches final.
Proof.
  intros * Run. induction Run as [s|s depth o rest last Done More IH];
    intros [|k clocks] log h Size Times Log Scan;try discriminate.
  - exists [],h. constructor.
  - injection Size as Size. apply Forall_cons_iff in Times as [Now Later].
    destruct s as [V m]. cbn [memory next] in Scan.
    pose proof (observation_table_clock E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan _ Now) as Read.
    pose proof (observed_retry_source E low under args log ids data V m p q M k a b im extra R x l D y r t u Read) as Table.
    pose proof (proj2 (observed_diagnosis E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan depth o Done)) as Answer.
    destruct (replay_arithmetic E low under args log ids data V m p q M k a b im extra R x l D y r t u Read h sc env Log) as (first & mid & Call).
    pose proof (proj1 (arithmetic_scope E im extra sc env M k a b t u V m R D x y r h first mid Call
      (audited_arena _ _ Log))) as Scope.
    assert (NextLog : audit_events (log ++ first) = Some mid).
    { unfold audit_events in *. rewrite replay_append,Log. exact (proj1 (proj2 Scope)). }
    destruct (observed_execution E low under args log ids data V m p q M n a b im extra R x l D y r t u Scan) as (out & _ & Unique & Post & Next).
    specialize (Unique _ _ Done). subst out.
    pose proof (proj2 (observation_no_leak _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next
      _ _ _ _ _ Log Scope (le_n _)) eq_refl) as Again.
    destruct (IH clocks (log ++ first) mid Size Later NextLog Again)
      as (tail & final & Rest).
    exists (first::tail),final.
    exact (ReplayAttempt E im extra sc env M a b t u R D x y r p q (State V m) depth o rest last
      h k clocks first mid tail final Done Answer Table Call Rest).
Qed.

Theorem replay_complete : forall E low under args log ids data V m p q M n a b im extra R x l D y r t u,
  observe_pair E low under args log ids data V m p q M n a b =
    Some (im,extra,(((R,x),l),((D,y),r),(t,u))) ->
  forall h sc env os last clocks,
  audit_events log = Some h -> length clocks = length os -> Forall (fun k => n <= k) clocks ->
  (attempts E (RLoc p) (RLoc q) (State V m) os last <->
    exists batches final, replayed_attempts E im extra sc env M a b t u R D x y r p q (State V m) os last h clocks batches final).
Proof.
  intros * Scan * Log Size Times. split.
  - intros Run.
    exact (replay_every_attempt E low under args ids data p q M n a b im extra R x l D y r t u
      sc env _ _ _ Run clocks log h Size Times Log Scan).
  - intros (batches & final & Run).
    exact (proj1 (replay_origin E im extra sc env M a b t u R D x y r p q (State V m) os last
      h clocks batches final Run)).
Qed.
