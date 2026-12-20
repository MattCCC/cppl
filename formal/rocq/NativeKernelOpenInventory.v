(* Check every charge against the live pair at that donor position.
   External blocks can include the original source table and other
   objects. A repeated key needs no free space. *)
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
From CppL Require Import NativeKernelTableInventory.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition open_log E reserve n t u heap tag loc (found : bool) z i t' full tag' loc' actions :=
  if found then
    t' = t /\ full = heap /\ tag' = tag /\ loc' = loc /\ actions = []
  else exists j,
    let p := local_address E reserve loc t u j in
    n <= j < z /\ serves_node E j = None /\ room_for E (inventory heap) p = true /\
    ~ In z (cells t ++ cells u) /\ cells t' = insert_at i z (cells t) /\
    actions = [GrantBlock (serial heap) (node_at E p)] /\
    full = push_node E heap p /\ tag' = put_ticket tag z (serial heap) /\
    loc' = put_block loc z (node_at E p).

Theorem open_log_replay : forall E reserve n t u heap tag loc found z i t' full tag' loc' actions lower,
  two_tables heap lower reserve tag loc t u ->
  open_log E reserve n t u heap tag loc found z i t' full tag' loc' actions ->
  replay_events heap actions = Some full /\ two_tables full lower reserve tag' loc' t' u.
Proof.
  intros * Frame Log. unfold open_log in Log. destruct found.
  - destruct Log as (-> & -> & -> & -> & ->). now split.
  - destruct Log as (j & Time & Grant & Room & Fresh & Rows & -> & -> & -> & ->).
    pose proof (node_can_enter _ _ _ (two_tables_ok _ _ _ _ _ _ _ Frame) Room) as Push.
    split;[cbn [replay_events];now rewrite Push|].
    exact (two_insert _ _ _ _ _ _ _ _ _ _ _ _ Frame Fresh Rows Push).
Qed.

Lemma open_log_serial : forall E reserve n t u heap tag loc found z i t' full tag' loc' actions,
  open_log E reserve n t u heap tag loc found z i t' full tag' loc' actions ->
  serial full = (if found then serial heap else S (serial heap)) /\
  grant_count actions = (if found then 0 else 1).
Proof.
  intros * Log. unfold open_log in Log. destruct found.
  - destruct Log as (_ & -> & _ & _ & ->). now split.
  - destruct Log as (j & _ & _ & _ & _ & _ & -> & -> & _). now split.
Qed.

Lemma open_log_older : forall E reserve n t u heap tag loc found z i t' full tag' loc' actions,
  open_log E reserve n t u heap tag loc found z i t' full tag' loc' actions ->
  forall x, In x (cells t ++ cells u) -> tag' x = tag x /\ loc' x = loc x.
Proof.
  intros * Log x Member. unfold open_log in Log. destruct found.
  - destruct Log as (_ & _ & -> & -> & _). now split.
  - destruct Log as (j & _ & _ & _ & Fresh & _ & _ & _ & -> & ->).
    unfold put_ticket,put_block. destruct (Nat.eqb_spec x z);[subst;contradiction|now split].
Qed.

Lemma granted_cell_new : forall E f a c b d g h t u M n V m j z,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  n <= j < z -> ~In z (cells t ++ cells u).
Proof.
  intros * [_ [_ [_ [[T Bound _ _] [U _ _ _]]]]] Time Member.
  cbn [memory next] in Bound,T,U. apply in_app_or in Member as [Left|Right].
  - pose proof (nodes_cells_below _ _ _ _ _ (table_nodes _ _ _ _ _ T) Bound Left). lia.
  - pose proof (nodes_cells_below _ _ _ _ _ (table_nodes _ _ _ _ _ U) Bound Right). lia.
Qed.

Theorem charge_new_cell : forall E f a c b d g h t u M n V m heap lower reserve tag z i t',
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  two_tables heap lower reserve tag f t u ->
  node_grant (charged_policy E reserve f t u) n z ->
  cells t' = insert_at i z (cells t) ->
  exists full actions tag' fresh,
    fits_node E (RInt (KU 32)) (RInt (KI 128)) f (cells t ++ cells u) fresh /\
    open_log E reserve n t u heap tag f false z i t' full tag' (put_block f z fresh) actions.
Proof.
  intros * Pair Frame (j & Time & Allowed) Rows.
  change (serves_node (charged_policy E reserve f t u) j = None) in Allowed.
  destruct (proj1 (two_grant _ _ _ _ _ _ _ _ _ Frame) Allowed) as [Request Room].
  pose proof Pair as [_ [_ [Resident _]]].
  pose proof (proj1 (automatic_placement E reserve (active_nodes f t u) j) Allowed) as [_ InUse].
  rewrite available_append in InUse. apply Bool.andb_true_iff in InUse as [Here Away].
  destruct (available_fits _ _ _ _ _ _ Resident Here) as [Fits Aligned].
  pose (p := local_address E reserve f t u j).
  exists (push_node E heap p),[GrantBlock (serial heap) (node_at E p)],
    (put_ticket tag z (serial heap)),(node_at E p).
  split;[exact Fits|]. unfold open_log. exists j.
  split;[exact Time|]. split;[exact Request|]. split;[exact Room|].
  split;[exact (granted_cell_new _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair Time)|].
  split;[exact Rows|]. repeat split;reflexivity.
Qed.
