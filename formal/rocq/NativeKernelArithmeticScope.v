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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Theorem arithmetic_scope : forall E im extra sc env M n a b t u V m R D x y r h events last,
  arithmetic_replay E im extra sc env M n a b t u V m R D x y r h events last -> arena_ok h ->
  scoped_run h events last [] /\ serial last <= serial h + length R + length D /\
  ((serial last < serial h + length R /\
    exists count j e, predict_copy E h n t = CopyStops count j e /\
      serial last = serial h + count) \/
   (serial h + length R <= serial last /\
     exists d s z, planned_local E h n t a d (State M n) = Some (Returned s z) /\
       copy_local E a d (State M n) = Some (Returned s z))).
Proof.
  intros * Run Ok.
  destruct Run as [h d s e count j Done Keep Class Abort Price Short|
     h d s t' ps trace final Done Copy Tree Rows Unique Plan Blocks Form].
  - split;[exact (predicted_release _ _ _ _ _ _ _ _ Abort Price)|].
    cbn [after_refusal serial]. split;[lia|]. left. split;[lia|].
    exists count,j,e. exact (conj Price eq_refl).
  - destruct (predict_site R D x y) as [site|] eqn:Predict.
    + split;[exact (error_copy_scope E h (outside_table im r D extra) sc env n (nested_mapping im r D u)
      b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ps site trace final Form Ok)|].
      destruct (proj1 (error_copy_charges E h (outside_table im r D extra) sc env n (nested_mapping im r D u)
      b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ps site trace final Form Rows)) as [Lo Hi].
      split;[exact Hi|]. right. split;[exact Lo|]. exists d,s,(RVal (VObj s_table [(s_root,owner_of t')])). exact (conj Done Copy).
    + destruct Form as (steps & heap & local & order & Receipt & P & -> & ->).
      pose proof (copy_scope E h (outside_table im r D extra) sc env n (nested_mapping im r D u)
      b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ps _ steps heap local Receipt Ok) as Part.
      split;[exact (scoped_dispose _ _ _ _ Part _ P)|].
      destruct (proj1 (copy_count E h (outside_table im r D extra) sc env n (nested_mapping im r D u)
      b m 0 u (memory (install_map V m u)) (S m) R D x y t' s ps _ steps heap local Receipt Rows)) as [Lo Hi].
      split;[exact Hi|]. right. split;[exact Lo|]. exists d,s,(RVal (VObj s_table [(s_root,owner_of t')])). exact (conj Done Copy).
Qed.

Theorem arithmetic_meter : forall E im extra sc env M n a b t u V m R D x y r h events last,
  arithmetic_replay E im extra sc env M n a b t u V m R D x y r h events last -> arena_ok h ->
  active last = active h /\ length events = 2 * (serial last - serial h) /\
  length events <= 2 * (length R + length D) /\
  peak_limit h events (length R + length D).
Proof.
  intros * Run Ok.
  destruct (arithmetic_scope E im extra sc env M n a b t u V m R D x y r h events last Run Ok)
    as (Scope & Limit & _).
  pose proof (proj1 (scoped_retirement _ _ _ Scope)) as Size.
  split;[exact (no_local_blocks _ _ (proj2 (proj2 Scope)))|].
  split;[exact Size|]. split;[lia|].
  intros prefix suffix Cut.
  destruct (scoped_prefix _ _ _ _ Scope _ _ Cut) as (mid & local & [_ [Steps Own]] & Clocks & Bound).
  exists mid,local. split;[exact Steps|]. split;[exact Own|lia].
Qed.

Theorem arithmetic_copy_boundary : forall E im extra sc env M n a b t u V m R D x y r h events last,
  arithmetic_replay E im extra sc env M n a b t u V m R D x y r h events last -> arena_ok h -> retry_source M a t R n ->
  (predict_copy E h n t = CopyFits <-> 2 * length R <= length events) /\
  (forall count j e, predict_copy E h n t = CopyStops count j e ->
    count < length R /\ length events = 2 * count).
Proof.
  intros * Run Ok (Table & Bound & Rows & Fit).
  pose proof (proj1 (proj2 (arithmetic_meter E im extra sc env M n a b t u V m R D x y r h events last Run Ok))) as Cost.
  destruct (arithmetic_scope E im extra sc env M n a b t u V m R D x y r h events last Run Ok)
    as (_ & _ & [(Short & count & j & e & Price & Clock)|(Enough & d & s & z & Copy & _)]).
  - rewrite Price. split;[split;[discriminate|lia]|].
    intros k i err Eq. injection Eq as <- <- <-. lia.
  - pose proof (proj1 (simulation_at_depth E h M n a t R Ok Table Bound Rows Fit d
      (Returned s z) Copy)) as Good.
    rewrite Good. split;[split;[lia|reflexivity]|discriminate].
Qed.
