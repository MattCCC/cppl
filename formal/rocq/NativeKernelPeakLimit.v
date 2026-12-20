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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition peak_limit h events slots :=
  forall prefix suffix, events = prefix ++ suffix ->
    exists mid local, replay_events h prefix = Some mid /\
      owns_prefix mid (active h) local /\ length local <= slots.

Lemma cut_join : forall A (xs ys first last : list A), xs ++ ys = first ++ last ->
  (exists middle, xs = first ++ middle /\ last = middle ++ ys) \/
  (exists middle, first = xs ++ middle /\ ys = middle ++ last).
Proof.
  intros A xs. induction xs as [|a xs IH];intros ys first last Split.
  - right. exists first. exact (conj eq_refl Split).
  - destruct first as [|b first].
    + left. exists (a::xs). exact (conj eq_refl (eq_sym Split)).
    + cbn [app] in Split. injection Split as -> Eq.
      destruct (IH _ _ _ Eq) as [(mid & -> & End)|(mid & -> & End)].
      * left. exists mid. exact (conj eq_refl End).
      * right. exists mid. exact (conj eq_refl End).
Qed.

Theorem closed_append : forall h first mid second last,
  scoped_run h first mid [] -> scoped_run mid second last [] ->
  scoped_run h (first ++ second) last [].
Proof.
  intros * [Ok [Left Released]] [_ [Right Rest]].
  split;[exact Ok|]. split.
  - now rewrite replay_append,Left.
  - rewrite (no_local_blocks _ _ Released) in Rest. exact Rest.
Qed.

Theorem peak_append : forall h first mid second slots,
  scoped_run h first mid [] -> peak_limit h first slots -> peak_limit mid second slots ->
  peak_limit h (first ++ second) slots.
Proof.
  intros * [_ [Run Closed]] Left Right prefix suffix Cut.
  destruct (cut_join _ _ _ _ _ Cut) as [(middle & First & End)|(middle & -> & Next)].
  - exact (Left prefix middle First).
  - destruct (Right middle suffix Next) as (last & local & Step & Own & Bound).
    exists last,local. rewrite (no_local_blocks _ _ Closed) in Own.
    rewrite replay_append,Run. exact (conj Step (conj Own Bound)).
Qed.

Theorem settled_size : forall E im extra sc env M n a b t u V m R D x y r payload h events last,
  settled_call E im extra sc env M n a b t u V m R D x y r payload h events last -> arena_ok h ->
  active last = active h /\ length events = 2 * (serial last - serial h) /\
  length events <= 2 * (length R + length D) /\
  peak_limit h events (length R + length D).
Proof.
  intros * Run Ok.
  destruct (settled_scope E im extra sc env M n a b t u V m R D x y r payload h events last Run Ok) as [Scope Limit].
  pose proof (proj1 (scoped_retirement _ _ _ Scope)) as Size.
  split;[exact (no_local_blocks _ _ (proj2 (proj2 Scope)))|].
  split;[exact Size|]. split;[lia|].
  intros prefix suffix Cut.
  destruct (scoped_prefix _ _ _ _ Scope _ _ Cut) as (mid & local & [_ [Steps Own]] & Clocks & Bound).
  exists mid,local. split;[exact Steps|]. split;[exact Own|lia].
Qed.
