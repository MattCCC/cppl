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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition delivered_table E initial reserve a c b d h u R D s w final local :=
  exists tag' loc' last g',
    local = tickets tag' loc' (cells last) /\
    two_tables final (active initial) reserve tag' loc' last u /\
    term_pair E loc' a c b d g' h last u s w /\
    rows last = enc_terms (subtract_rows D R).

Definition run_limit initial trace final (local : grants) (R D : list (nat * Z)) :=
  serial initial + length R <= serial final <= serial initial + length R + length D /\
  length trace + length local <= 2 * (length R + length D) /\
  (forall prefix suffix, trace = prefix ++ suffix ->
    exists mid held, replay_events initial prefix = Some mid /\
      owns_prefix mid (active initial) held /\ length held <= length R + length D).

Definition accounted_end E low under owners log ids data im extra initial opens heap reserve u tag f t
    steps a c b d h pre view how s w R D :=
  exists trace final local,
    delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view how s w
      trace final local /\
    caller_account E low under owners log ids data im extra initial trace final local /\
    run_limit initial trace final local R D /\
    match how with
    | Continue => delivered_table E initial reserve a c b d h u R D s w final local
    | _ => local = [] /\ active final = active initial /\
        recorded_image E low under owners (log ++ trace) ids data = Some (im,extra)
    end.

Theorem account_delivery : forall E low under owners log ids data im extra initial opens heap reserve u tag f t
    steps a c b d h pre view how s w R D x y,
  recorded_image E low under owners log ids data = Some (im,extra) ->
  audit_events log = Some initial -> replay_events initial opens = Some heap ->
  serial heap = serial initial + length (cells t) -> rows t = enc_terms R ->
  logged_end E (active initial) reserve u heap tag f t steps a c b d h pre view how s w ->
  next pre <= next s -> length steps <= length D ->
  exits E a c b d h u R D x y s w how ->
  accounted_end E low under owners log ids data im extra initial opens heap reserve u tag f t
    steps a c b d h pre view how s w R D.
Proof.
  intros * Image Log Copy Clock Rows Trail Time Bound Post.
  destruct (delivery_exists E initial opens heap reserve u tag f t steps a c b d h pre view how s w Trail)
    as (trace & final & local & End).
  pose proof (delivered_run E initial opens heap reserve u tag f t steps a c b d h pre view how s w
    trace final local (audited_arena _ _ Log) Copy End) as Run.
  pose proof (account_run _ _ _ _ _ _ _ _ _ _ _ _ _ Image Log Run) as Account.
  exists trace,final,local. split;[exact End|]. split;[exact Account|]. split.
  - exact (delivery_bounds E initial opens heap reserve u tag f t steps a c b d h pre view how s w
      trace final local R D Clock End Run Bound (copied_count _ _ Rows)).
  - assert (Fail : how <> Continue ->
      local = [] /\ active final = active initial /\
      recorded_image E low under owners (log ++ trace) ids data = Some (im,extra)).
    { intros Bad. destruct (delivered_failed E initial opens heap reserve u tag f t steps a c b d h
        pre view how s w trace final local End Bad) as [Empty Same].
      destruct Account as [_ [_ [_ [_ Recover]]]]. exact (conj Empty (conj Same (Recover Empty))). }
    destruct how; [|apply Fail;discriminate|apply Fail;discriminate].
    exact (delivery_success E initial opens heap reserve u tag f t steps a c b d h pre view s w
      trace final local R D x y End Time Post).
Qed.

Theorem success_count : forall E initial reserve a c b d h u R D s w final local,
  delivered_table E initial reserve a c b d h u R D s w final local ->
  length local = length (subtract_rows D R).
Proof.
  intros * (tag & loc & last & g & -> & _ & _ & Rows).
  unfold tickets. rewrite length_map. exact (copied_count _ _ Rows).
Qed.

Theorem success_cost : forall E initial reserve a c b d h u R D s w final local trace,
  delivered_table E initial reserve a c b d h u R D s w final local ->
  scoped_run initial trace final local ->
  length trace + length (subtract_rows D R) = 2 * (serial final - serial initial).
Proof.
  intros * Table Run. pose proof (success_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Table).
  pose proof (scoped_cost _ _ _ _ Run). lia.
Qed.
