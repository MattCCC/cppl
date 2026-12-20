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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The request that failed must be interpreted before releasing the
   copy. Freeing the copy can make an otherwise impossible request fit. *)
Theorem failed_request : forall E a c b d h u R D steps pre view e,
  walk_result E a c b d h u R D steps pre view (Failed e) ->
  exists A m j, In (Trial A (Some (m,j))) steps /\
    serves_node A j = Some e /\ next view = S m /\ j < next pre.
Proof.
  intros * (prefix & v & y & tail & _ & _ & _ & _ & _ & f & g & t & _ & _ &
    front & A & m & j & -> & End).
  exists A,m,j. split;[apply in_or_app;right;now left|exact End].
Qed.

Theorem delivery_clock : forall E initial opens heap reserve u tag f t steps
    a c b d h pre view how s w trace final local F,
  delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view how s w trace final local ->
  Forall (routed F) steps ->
  serial final = serial heap + total_charge (row_charge F) steps.
Proof.
  intros * (changes & full & code & loc & last & g & Trail & _ & _ & _ & -> & -> & ->) All.
  pose proof (checker_serial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail All) as Clock.
  destruct how;exact Clock.
Qed.

Theorem denial_clock : forall E initial opens heap reserve u tag f t steps
    a c b d h pre view e s w trace final local R D,
  delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view (Failed e) s w
    trace final local ->
  walk_result E a c b d h u R D steps pre view (Failed e) ->
  S (serial final) = serial heap + total_charge row_attempt steps.
Proof.
  intros * (changes & full & code & loc & last & g & Trail & _ & _ & _ & -> & -> & ->) Walk.
  destruct (failed_request _ _ _ _ _ _ _ _ _ _ _ _ _ Walk) as (A & m & j & Member & Bad & _).
  rewrite (refusal_cost _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail _ _ _ _ Member Bad).
  cbn [close_arena serial].
  rewrite (serial_exact _ _ _ (trail_replay _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail)). lia.
Qed.

Theorem denial_diagnosis : forall E initial opens heap reserve u tag f t steps
    a c b d h pre view e s w trace final local R D F,
  delivery_log E initial opens heap reserve u tag f t steps a c b d h pre view (Failed e) s w
    trace final local ->
  walk_result E a c b d h u R D steps pre view (Failed e) ->
  Forall (routed F) steps ->
  exists changes full code loc last accepted m j,
    let A := charged_policy E reserve loc last u in
    trace = opens ++ changes ++ relinquish (tickets code loc (cells last)) /\
    replay_events heap changes = Some full /\
    two_tables full (active initial) reserve code loc last u /\
    steps = accepted ++ [Trial A (Some (m,j))] /\ Forall no_refusal accepted /\
    next view = S m /\ j < next pre /\
    serves_row F m = Some e /\ serves_node A j = Some e /\
    (serves_node E j <> None \/
      (~ space_for E (inventory full) 1 /\ forall p, room_for E (inventory full) p <> true)).
Proof.
  intros * (changes & full & code & loc & last & g & Trail & _ & _ & _ & -> & -> & ->) Walk All.
  destruct (failed_request _ _ _ _ _ _ _ _ _ _ _ _ _ Walk) as (A & m & j & Member & Bad & Time & Later).
  destruct (last_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail _ _ _ _ Member Bad)
    as (accepted & Steps & Good & -> & Reason).
  exists changes,full,code,loc,last,accepted,m,j. cbn zeta.
  split;[reflexivity|]. split;[exact (trail_replay _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail)|].
  split;[exact (trail_destination _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail)|].
  split;[exact Steps|]. split;[exact Good|]. split;[exact Time|]. split;[exact Later|].
  split.
  - rewrite Forall_forall in All. exact (eq_trans (All _ Member) Bad).
  - split;[exact Bad|]. destruct (serves_node E j) eqn:Raw.
    + left. discriminate.
    + right. exact (refusal_capacity _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail _ _ _ _ Member Bad Raw).
Qed.

Theorem denial_recovered : forall E low under owners log ids data im extra initial opens heap reserve u tag f t
    steps a c b d h pre view e s w R D,
  accounted_end E low under owners log ids data im extra initial opens heap reserve u tag f t
    steps a c b d h pre view (Failed e) s w R D ->
  walk_result E a c b d h u R D steps pre view (Failed e) ->
  exists trace final,
    audit_events (log ++ trace) = Some final /\
    active final = active initial /\
    recorded_image E low under owners (log ++ trace) ids data = Some (im,extra) /\
    S (serial final) = serial heap + total_charge row_attempt steps /\
    length trace = 2 * (serial final - serial initial) /\
    Forall (retired final) (issued trace).
Proof.
  intros * (trace & final & local & End & [Run [Audit _]] & _ & -> & Same & Image) Walk.
  destruct (scoped_retirement _ _ _ Run) as [Size [Gone _]].
  exists trace,final. split;[exact Audit|]. split;[exact Same|]. split;[exact Image|].
  split;[|exact (conj Size Gone)].
  exact (denial_clock E initial opens heap reserve u tag f t steps a c b d h pre view e s w
    trace final [] R D End Walk).
Qed.
