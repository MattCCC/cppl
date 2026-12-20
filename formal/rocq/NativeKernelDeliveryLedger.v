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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition remaining_tickets tag loc last how : grants :=
  match how with
  | Continue => tickets tag loc (cells last)
  | _ => []
  end.

Theorem trail_run : forall E initial opens heap reserve u tag f t steps changes full tag' loc' last how,
  arena_ok initial -> replay_events initial opens = Some heap ->
  table_log E (active initial) reserve u heap tag f t steps changes full tag' loc' last ->
  scoped_run initial (opens ++ changes ++ close_events tag' loc' last how)
    (close_arena full (active initial) how) (remaining_tickets tag' loc' last how).
Proof.
  intros * Ok Clone Trail.
  pose proof (trail_destination _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail) as End.
  split;[exact Ok|]. split.
  - rewrite replay_append,Clone. exact (proj1 (trail_closed _ _ _ _ _ _ _ _ _ _ _ _ _ _ how Trail)).
  - exact (close_ownership _ _ _ _ _ _ _ how End).
Qed.

Theorem trail_cost : forall E initial heap reserve u tag f t steps changes full tag' loc' last how,
  serial heap = serial initial + length (cells t) ->
  table_log E (active initial) reserve u heap tag f t steps changes full tag' loc' last ->
  let final := close_arena full (active initial) how in
  serial final = serial initial + length (cells t) + grant_count changes /\
  serial initial + length (cells t) <= serial final <=
    serial initial + length (cells t) + length steps.
Proof.
  intros * Count Trail final.
  pose proof (serial_exact _ _ _ (trail_replay _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail)).
  destruct (trail_balance _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail) as [_ [Bound _]].
  unfold final. destruct how; cbn [close_arena serial]; lia.
Qed.

Theorem walk_limit : forall E a c b d h u R work steps s w how,
  walk_result E a c b d h u R work steps s w how ->
  length steps <= length work /\ (how <> Continue -> 0 < length steps).
Proof.
  intros * Post. destruct how.
  - destruct Post as [Size _]. split;[lia|congruence].
  - destruct Post as (prefix & v & y & tail & -> & Size & _).
    rewrite length_app. cbn [length]. lia.
  - destruct Post as (prefix & v & y & tail & -> & Size & _).
    rewrite length_app. cbn [length]. lia.
Qed.

Definition delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view how s w
    trace final local :=
  exists changes full tag' loc' last g',
    table_log E (active initial) reserve u heap tag f t steps changes full tag' loc' last /\
    term_pair E loc' a c b d g' h last u pre view /\
    memory s = kept how (memory pre) (drop a (dropped last (memory pre))) /\
    memory w = kept how (memory view) (drop c (memory view)) /\
    trace = opens ++ changes ++ close_events tag' loc' last how /\
    final = close_arena full (active initial) how /\
    local = remaining_tickets tag' loc' last how.

Theorem delivery_exists : forall E initial (opens : list allocation_action) heap reserve u tag f t
    steps a c b d h pre view how s w,
  logged_end E (active initial) reserve u heap tag f t steps a c b d h pre view how s w ->
  exists trace final local, delivery_log E initial opens heap reserve u tag f t steps
    a c b d h pre view how s w trace final local.
Proof.
  intros * (changes & full & tag' & loc' & last & g' & Trail & Pair & A & C).
  exists (opens ++ changes ++ close_events tag' loc' last how),
    (close_arena full (active initial) how),(remaining_tickets tag' loc' last how).
  exists changes,full,tag',loc',last,g'.
  exact (conj Trail (conj Pair (conj A (conj C (conj eq_refl (conj eq_refl eq_refl)))))).
Qed.

Theorem delivered_run : forall E initial opens heap reserve u tag f t steps a c b d h pre view how s w trace final local,
  arena_ok initial -> replay_events initial opens = Some heap ->
  delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view how s w trace final local ->
  scoped_run initial trace final local.
Proof.
  intros * Ok Copy (changes & full & tag' & loc' & last & g' & Trail & _ & _ & _ & -> & -> & ->).
  exact (trail_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ok Copy Trail).
Qed.

Theorem delivered_failed : forall E initial opens heap reserve u tag f t steps a c b d h pre view how s w trace final local,
  delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view how s w trace final local ->
  how <> Continue -> local = [] /\ active final = active initial.
Proof.
  intros * (changes & full & tag' & loc' & last & g' & Trail & _ & _ & _ & -> & -> & ->) Bad.
  destruct how;[contradiction| |];split;reflexivity.
Qed.
