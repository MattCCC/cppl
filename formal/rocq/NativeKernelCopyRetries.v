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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The service consults the live blocks. A fresh serial number affects
   the grant tickets, but does not change the choice of address. *)
Theorem restored_plan : forall E h g n t a, active g = active h ->
  planned_local E g n t a = planned_local E h n t a /\
  predict_copy E g n t = predict_copy E h n t /\
  forall k, prefix_addresses E g t k = prefix_addresses E h t k.
Proof.
  intros * Same. unfold planned_local,copy_service,predict_copy,clone_slots,
    prefix_addresses,inventory. rewrite Same. repeat split.
Qed.

Definition failed_copy E h M a t n d s e :=
  planned_local E h n t a d (State M n) = Some (Raised s e).

(* After a throw the next attempt starts with the actual next clock.
   The source executions alone determine this list. *)
Inductive copy_failures E h M a t : nat -> list (nat * state * exception_kind) -> nat -> Prop :=
| NoFailures : forall n, copy_failures E h M a t n [] n
| AnotherFailure : forall n d s e more last,
    failed_copy E h M a t n d s e ->
    copy_failures E h M a t (next s) more last ->
    copy_failures E h M a t n ((d,s,e)::more) last.

Theorem retry_equiv : forall E h M a t n tries last,
  copy_failures E h M a t n tries last ->
  forall g, active g = active h -> copy_failures E g M a t n tries last.
Proof.
  intros * Run. induction Run as [n|n d s e rest last One More IH];intros g Same.
  - constructor.
  - constructor;[|exact (IH g Same)].
    unfold failed_copy. rewrite (proj1 (restored_plan E h g n t a Same)). exact One.
Qed.

Definition retry_source M a t R n :=
  table_holds index_domain index_less M a t /\ below n M /\
  rows t = enc_terms R /\ rows_fit R.

Theorem retry_step : forall E h M a t R n d s e,
  arena_ok h -> retry_source M a t R n -> failed_copy E h M a t n d s e ->
  memory s = M /\ only_allocation e /\ retry_source M a t R (next s) /\
  refused_copy E h n t (next s) e /\
  exists k j, predict_copy E h n t = CopyStops k j e /\
    k < length R /\ S n + k <= j < next s.
Proof.
  intros * Ok (Tree & Bound & Rows & Fit) One.
  destruct (simulation_at_depth E h M n a t R Ok Tree Bound Rows Fit d (Raised s e) One)
    as (Memory & Storage & Reject & k & j & Pred & Small & Clock).
  split;[exact Memory|]. split;[exact Storage|]. split.
  - exact (conj Tree (conj (below_later n (next s) M Bound ltac:(lia)) (conj Rows Fit))).
  - split;[exact Reject|]. exists k,j. exact (conj Pred (conj Small Clock)).
Qed.

Theorem retry_outcomes : forall E h M a t R n tries last,
  copy_failures E h M a t n tries last -> arena_ok h -> retry_source M a t R n ->
  n + 2 * length tries <= last /\ retry_source M a t R last /\
  Forall (fun item => memory (snd (fst item)) = M /\ only_allocation (snd item)) tries.
Proof.
  intros * Run Ok. induction Run as [n|n d s e rest last One More IH];intros Source.
  - split;[cbn;lia|]. split;[exact Source|constructor].
  - destruct (retry_step E h M a t R n d s e Ok Source One)
      as (Memory & Storage & Next & _ & k & j & _ & _ & Clock).
    destruct (IH Next) as (Time & Valid & Good).
    split;[cbn [length];lia|]. split;[exact Valid|].
    constructor;[exact (conj Memory Storage)|exact Good].
Qed.
