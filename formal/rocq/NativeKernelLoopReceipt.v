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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The caller can keep a successful result or release all its nodes.
   Both reported runs and the arena use the same charged steps. *)
Definition loop_receipt E initial opens heap reserve tag f t sc env a c b d h u M n V m
    R D x y payload trace final local :=
  exists steps F pre view s w,
    Forall (routed F) steps /\
    let left := reported E E sc env x y (release_terms a) (source_loop E a b steps) in
    let right := reported E F sc env x y (free_cell c) (checker_loop E F c d h) in
    let end_log := fun how =>
      delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view how s w
        trace final local in
    ((length steps = length D /\ payload = enc_expression (subtract_rows D R) (x-y) /\
      ends left (State M n) (Returned s None) /\ ends right (State V m) (Returned w None) /\
      delivered_table E initial reserve a c b d h u R D s w final local /\ end_log Continue) \/
     (exists e, rejected_request E reserve steps e /\
      ends left (State M n) (Raised s e) /\ ends right (State V m) (Raised w e) /\
      walk_result E a c b d h u R D steps pre view (Failed e) /\ end_log (Failed e))).

#[local] Opaque source_loop checker_loop reported release_terms free_cell exit_policy term_pair
  enc_expression subtract_rows charge explains_refusal.

Theorem witnessed_receipt : forall E low under owners log ids data im extra initial opens heap reserve
    tag f t sc env a c b d h u M n V m R D x y payload,
  witnessed_runs E low under owners log ids data im extra initial opens heap reserve
    tag f t sc env a c b d h u M n V m R D x y payload ->
  exists trace final local, loop_receipt E initial opens heap reserve tag f t sc env a c b d h u M n V m
    R D x y payload trace final local.
Proof.
  intros * (steps & F & pre & view & s & w & _ & Route & Pair).
  destruct Pair as [(Count & Value & Left & Right & _ & trace & final & local & Log & _ & _ & Table)|
    (e & Reject & Left & Right & Walk & trace & final & local & Log & _)].
  - exists trace,final,local,steps,F,pre,view,s,w. split;[exact Route|].
    left. exact (conj Count (conj Value (conj Left (conj Right (conj Table Log))))).
  - exists trace,final,local,steps,F,pre,view,s,w. split;[exact Route|].
    right. exists e. exact (conj Reject (conj Left (conj Right (conj Walk Log)))).
Qed.

Theorem receipt_delivery : forall E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y payload trace final local,
  loop_receipt E initial opens heap reserve tag f t sc env a c b d h u M n V m
    R D x y payload trace final local ->
  exists steps F pre view s w how,
    Forall (routed F) steps /\ length steps <= length D /\
    delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view how s w
      trace final local /\
    ((how = Continue /\ length local = length (subtract_rows D R)) \/
     (exists e, how = Failed e /\ local = [] /\
       S (serial final) = serial heap + total_charge row_attempt steps)).
Proof.
  intros * (steps & F & pre & view & s & w & Route & Result).
  destruct Result as [(Count & _ & _ & _ & Table & Log)|(e & _ & _ & _ & Walk & Log)].
  - exists steps,F,pre,view,s,w,Continue. split;[exact Route|]. split;[lia|].
    split;[exact Log|]. left. split;[reflexivity|].
    exact (success_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Table).
  - exists steps,F,pre,view,s,w,(Failed e). split;[exact Route|].
    split;[exact (proj1 (walk_limit _ _ _ _ _ _ _ _ _ _ _ _ _ Walk))|].
    split;[exact Log|]. right. exists e. split;[reflexivity|].
    split;[exact (proj1 (delivered_failed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Log
      ltac:(discriminate)))|].
    exact (denial_clock _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Log Walk).
Qed.

Theorem receipt_scope : forall E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y payload trace final local,
  loop_receipt E initial opens heap reserve tag f t sc env a c b d h u M n V m
    R D x y payload trace final local ->
  arena_ok initial -> replay_events initial opens = Some heap ->
  scoped_run initial trace final local.
Proof.
  intros E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y payload trace final local Result Ok Clone.
  destruct (receipt_delivery E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y payload trace final local Result)
    as (steps & F & pre & view & s & w & how & _ & _ & End & _).
  exact (delivered_run E initial opens heap reserve u tag f t steps a c b d h pre view how s w
    trace final local Ok Clone End).
Qed.

Theorem receipt_count : forall E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y payload trace final local,
  loop_receipt E initial opens heap reserve tag f t sc env a c b d h u M n V m
    R D x y payload trace final local ->
  serial heap <= serial final <= serial heap + length D /\
  (local = [] \/ length local = length (subtract_rows D R)).
Proof.
  intros E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y payload trace final local Result.
  destruct (receipt_delivery E initial opens heap reserve tag f t sc env a c b d h u M n V m R D x y payload trace final local Result)
    as (steps & F & pre & view & s & w & how & Routes & Bound & End & Shape).
  pose proof (delivery_clock E initial opens heap reserve u tag f t steps a c b d h pre view how s w
    trace final local F End Routes) as Count.
  destruct End as (changes & full & code & loc & last & g & Trail & _).
  pose proof (proj1 (proj2 (trail_balance _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail))) as Budget.
  rewrite (charge_replay _ _ Routes),(trail_charges _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail) in Count.
  split;[lia|]. destruct Shape as [[_ Size]|(e & _ & Empty & _)];auto.
Qed.
