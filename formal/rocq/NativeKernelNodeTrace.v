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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Definition node_block E b := exists p, b = node_at E p /\ appropriate E p.
Definition grants_node E e := match e with
  | GrantBlock _ b => node_block E b
  | DropBlock _ _ => True
  end.
Definition node_trace E events := Forall (grants_node E) events.

Lemma node_block_list : forall E blocks, Forall (node_block E) blocks <->
  exists ps, blocks = map (node_at E) ps /\ Forall (appropriate E) ps.
Proof.
  intros E blocks. split.
  - intros All. induction All as [|b blocks [p [-> Fit]] _ IH].
    + now exists [];split;[|constructor].
    + destruct IH as (ps & -> & Valid). exists (p::ps). split;[reflexivity|now constructor].
  - intros (ps & -> & All). induction All.
    + constructor.
    + constructor;[now exists x|assumption].
Qed.

Theorem pool_node_trace : forall E blocks, Forall (node_block E) blocks ->
  forall pool, pool_partition blocks pool ->
  Forall (node_block E) (map snd (occupied pool)) /\ Forall (node_block E) (idle pool).
Proof.
  intros * All pool Part. apply Forall_app.
  eapply Permutation_Forall;[apply Permutation_sym;exact Part|assumption].
Qed.

Theorem slot_node : forall E blocks, Forall (node_block E) blocks ->
  forall pool e a mid, pool_partition blocks pool -> assign_slot pool e = Some (a,mid) ->
  grants_node E a.
Proof.
  intros * All pool [id b|id addr] a mid Part Step;cbn [assign_slot] in Step.
  - pose proof (proj2 (pool_node_trace _ _ All _ Part)) as Valid.
    destruct (idle pool);[discriminate|]. injection Step as <- <-. now inversion Valid.
  - destruct (take_grant id (occupied pool)) as [[c rest]|];[|discriminate].
    injection Step as <- <-. exact I.
Qed.

Theorem assigned_nodes : forall events E blocks, Forall (node_block E) blocks ->
  forall pool actions last, pool_partition blocks pool ->
  assign_all pool events = Some (actions,last) -> node_trace E actions.
Proof.
  induction events as [|e events IH]; intros E blocks All pool actions last Part Run.
  - injection Run as <- <-. constructor.
  - apply assign_cons in Run as (a & mid & rest & -> & Step & End).
    constructor;[exact (slot_node _ _ All _ _ _ _ Part Step)|].
    exact (IH _ _ All _ _ _ (assigned_partition _ _ Part _ _ _ Step) End).
Qed.

Theorem node_trace_split : forall E xs ys,
  node_trace E (xs ++ ys) <-> node_trace E xs /\ node_trace E ys.
Proof. unfold node_trace. intros. apply Forall_app. Qed.

Theorem node_trace_release : forall E order, node_trace E (relinquish order).
Proof.
  intros. induction order as [|[id b] order IH];constructor;[exact I|assumption].
Qed.

Theorem node_trace_grant : forall E ps id,
  node_trace E (grant_nodes E id ps) <-> Forall (appropriate E) ps.
Proof.
  intros E ps. induction ps as [|p ps IH];intros id.
  - split;constructor.
  - cbn [grant_nodes]. unfold node_trace in *.
    rewrite !Forall_cons_iff. split.
    + intros [[q [Eq Fit]] Tail]. split;[|now apply (IH (S id))].
      assert (Same : p = q).
      { exact (f_equal base Eq). }
      now subst.
    + intros [Fit Tail]. split;[now exists p|now apply (IH (S id))].
Qed.
