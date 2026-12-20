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
From CppL Require Import NativeKernelNodeRows.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Theorem released_nodes : forall E id ps, node_trace E (release_nodes E id ps).
Proof.
  intros E id ps. revert id. induction ps as [|p ps IH];intros id;[constructor|].
  cbn [release_nodes]. apply node_trace_split. split;[apply IH|].
  constructor;[exact I|constructor].
Qed.

Theorem cycle_nodes : forall E ps id, Forall (appropriate E) ps ->
  node_trace E (node_cycle E id ps).
Proof.
  intros * All. unfold node_cycle. rewrite node_trace_split,node_trace_grant.
  split;[assumption|apply released_nodes].
Qed.

Theorem refusal_nodes : forall E h t k, arena_ok h -> node_trace E (refusal_events E h t k).
Proof.
  intros * OK. apply cycle_nodes.
  destruct (place_nodes_sound _ _ _ _ (attempted_packed E (length (cells t)) (inventory h)))
    as [_ Pl].
  pose proof (proj2 (proj1 (layout_placement _ _ _ (proj2 (proj2 OK))) Pl)) as Fit.
  unfold prefix_addresses. rewrite Forall_forall in *. intros p Inside.
  apply Fit. rewrite <- (firstn_skipn k (attempted_nodes E (inventory h) (length (cells t)))).
  apply in_or_app. now left.
Qed.

Theorem clone_nodes : forall E start t ps,
  map (addresses (cells t) ps) (cells t) = ps ->
  Forall (appropriate E) ps -> node_trace E (clone_grants E start t ps).
Proof.
  intros * Chosen Fit. unfold clone_grants. apply node_trace_grant.
  pose proof (Permutation_map (addresses (cells t) ps) (preorder_cells t)) as Perm.
  rewrite Chosen in Perm. exact (Permutation_Forall (Permutation_sym Perm) Fit).
Qed.

Theorem copy_nodes : forall E initial reserve sc env
    n f b d h u V m R D x y t s ps payload trace final local,
  copy_receipt E initial reserve sc env n f b d h u V m R D x y t s ps payload trace final local ->
  physical E (inventory initial) ps -> node_trace E trace.
Proof.
  intros * Receipt [_ Fit]. unfold copy_receipt in Receipt.
  destruct Receipt as (heap & _ & _ & Chosen & _ & _ & Loop).
  eapply loop_nodes;[exact Loop|]. now apply clone_nodes.
Qed.

Theorem settled_nodes : forall E im extra sc env M n a b t u V m R D x y r payload h events last,
  settled_call E im extra sc env M n a b t u V m R D x y r payload h events last ->
  arena_ok h -> node_trace E events.
Proof.
  intros * Run OK.
  destruct Run as [h d s e count j Done Keep Class Abort Price Short|
     h d s t' ps trace final local order Done Tree Rows Unique Plan Blocks Receipt P].
  - now apply refusal_nodes.
  - apply node_trace_split. split;[|apply node_trace_release].
    eapply copy_nodes;[exact Receipt|assumption].
Qed.

Theorem settled_space : forall E im extra sc env M n a b t u V m R D x y r payload h events last,
  settled_call E im extra sc env M n a b t u V m R D x y r payload h events last ->
  arena_ok h -> space_for E (inventory h) (high_water 0 events).
Proof.
  intros * Run OK.
  pose proof (proj1 (settled_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run OK)) as Scope.
  eapply node_peak_space;[exact Scope|]. eapply settled_nodes;eassumption.
Qed.
