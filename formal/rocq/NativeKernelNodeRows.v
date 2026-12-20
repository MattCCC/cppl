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
From CppL Require Import NativeKernelTracePressure.
From CppL Require Import NativeKernelScopedPressure.
From CppL Require Import NativeKernelPressureSegments NativeKernelPressureAlarm NativeKernelAlarmPosition.
From CppL Require Import NativeKernelScopedAlarm.
From CppL Require Import NativeKernelPressurePool NativeKernelOwnerStorage NativeKernelImageClearance NativeKernelIdleSlots NativeKernelTicketShape NativeKernelSlotAssignment NativeKernelTicketRemoval NativeKernelPoolExecution NativeKernelPoolFeasibility.
From CppL Require Import NativeKernelScopedAssignment.
From CppL Require Import NativeKernelNodeTrace.
From CppL Require Import NativeKernelNodeNecessity.
From CppL Require Import NativeKernelRepackNodes NativeKernelPoolShortage.
From CppL Require Import NativeKernelCanonicalNodes NativeKernelTicketPressure.
From CppL Require Import NativeKernelPressureDiagnosis NativeKernelOpenInventory NativeKernelPoolGrowth.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem open_nodes : forall E reserve n t u heap tag loc found z i t' full tag' loc' actions,
  open_log E reserve n t u heap tag loc found z i t' full tag' loc' actions ->
  arena_ok heap -> node_trace E actions.
Proof.
  intros * Create OK. unfold open_log in Create. destruct found.
  - destruct Create as (_ & _ & _ & _ & ->). constructor.
  - destruct Create as (j & _ & _ & Room & _ & _ & -> & _).
    constructor;[|constructor]. exists (local_address E reserve loc t u j). split;[reflexivity|].
    exact (proj2 (proj1 (room_physical _ _ _ (proj2 (proj2 OK))) Room)).
Qed.

Theorem refunded_nodes : forall heap lower reserve tag f t u i x last full actions,
  refund heap lower reserve tag f t u i x last full actions -> forall E, node_trace E actions.
Proof.
  intros * (_ & _ & [[_ ->]|(_ & _ & -> & _)]) E;[constructor|].
  constructor;[exact I|constructor].
Qed.

Theorem changed_nodes : forall E reserve lower heap tag f t u n R v full tag' loc' last actions,
  cell_history E reserve lower heap tag f t u n R v full tag' loc' last actions ->
  arena_ok heap -> node_trace E actions.
Proof.
  intros * (opened & x & mid & adds & drops & -> & Open & _ & _ & Close) OK.
  apply node_trace_split. split.
  - exact (open_nodes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Open OK).
  - exact (refunded_nodes _ _ _ _ _ _ _ _ _ _ _ _ Close E).
Qed.

Theorem table_nodes : forall E lower reserve u heap tag f t steps changes full tag' loc' last,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  node_trace E changes.
Proof.
  intros * Trail. induction Trail;[constructor|constructor|].
  apply node_trace_split. split;[|assumption].
  eapply changed_nodes;[eassumption|]. eapply two_tables_ok;eassumption.
Qed.

Theorem close_nodes : forall E tag f t how,
  node_trace E (close_events tag f t how).
Proof. intros. destruct how;first [apply node_trace_release|constructor]. Qed.

Theorem delivery_nodes : forall E initial opens heap reserve u tag f t steps a c b d h
    pre view how s w trace final local,
  delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view how s w
    trace final local ->
  node_trace E opens -> node_trace E trace.
Proof.
  intros * (changes & full & tag' & loc' & last & g' & Trail & _ & _ & _ & -> & _) Start.
  rewrite !node_trace_split. split;[assumption|].
  split;[exact (table_nodes _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail)|apply close_nodes].
Qed.

Theorem loop_nodes : forall E initial opens heap reserve tag f t sc env a c b d h u M n V m
    R D x y payload trace final local,
  loop_receipt E initial opens heap reserve tag f t sc env a c b d h u M n V m
    R D x y payload trace final local ->
  node_trace E opens -> node_trace E trace.
Proof.
  intros * Receipt Start.
  destruct (receipt_delivery _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Receipt)
    as (steps & F & pre & view & s & w & how & _ & _ & Log & _).
  eapply delivery_nodes; eassumption.
Qed.
