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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma paired_contents : forall E f a c b d g h t u s w f' g' t',
  term_pair E f a c b d g h t u s w ->
  term_pair E f' a c b d g' h t' u s w ->
  g = g' /\ rows t = rows t'.
Proof.
  intros * [_ [_ [_ [[_ _ _ A] _]]]] [_ [_ [_ [[_ _ _ B] _]]]].
  rewrite A in B. now injection B.
Qed.

Theorem delivery_success : forall E initial opens heap reserve u tag f t steps
    a c b d h pre view s w trace final local R D x y,
  delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view Continue s w
    trace final local ->
  next pre <= next s -> exits E a c b d h u R D x y s w Continue ->
  exists tag' loc' last g',
    local = tickets tag' loc' (cells last) /\
    two_tables final (active initial) reserve tag' loc' last u /\
    term_pair E loc' a c b d g' h last u s w /\
    rows last = enc_terms (subtract_rows D R).
Proof.
  intros E initial opens heap reserve u tag f t steps a c b d h [N l] [W p] [N' j] [W' k]
    trace final local R D x y
    (changes & full & tag' & loc' & last & g' & Trail & Pair & A & C & -> & -> & ->)
    Time (_ & _ & f0 & g0 & t0 & Other & Rows).
  cbn [memory next kept] in A,C,Time. subst N' W'.
  pose proof (later_stores _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k Pair Time) as Last.
  exists tag',loc',last,g'. split;[reflexivity|].
  split;[exact (trail_destination _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail)|].
  split;[exact Last|].
  exact (eq_trans (proj2 (paired_contents _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Other)) Rows).
Qed.

Theorem delivery_bounds : forall E initial opens heap reserve u tag f t steps
    a c b d h pre view how s w trace final local (R D : list (nat * Z)),
  serial heap = serial initial + length (cells t) ->
  delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view how s w
    trace final local ->
  scoped_run initial trace final local -> length steps <= length D ->
  length (cells t) = length R ->
  serial initial + length R <= serial final <= serial initial + length R + length D /\
  length trace + length local <= 2 * (length R + length D) /\
  (forall prefix suffix, trace = prefix ++ suffix ->
    exists mid held, replay_events initial prefix = Some mid /\
      owns_prefix mid (active initial) held /\ length held <= length R + length D).
Proof.
  intros * Clock Log Run Bound Count.
  destruct Log as (changes & full & tag' & loc' & last & g' & Trail & _ & _ & _ & -> & -> & ->).
  pose proof (proj2 (trail_cost _ _ _ _ _ _ _ _ _ _ _ _ _ _ how Clock Trail)) as Range.
  pose proof (scoped_cost _ _ _ _ Run). split;[lia|]. split;[lia|].
  intros prefix suffix Cut.
  destruct (scoped_prefix _ _ _ _ Run _ _ Cut) as (mid & held & [_ [Steps Own]] & Clocks & Limit).
  exists mid,held. split;[exact Steps|]. split;[exact Own|lia].
Qed.
