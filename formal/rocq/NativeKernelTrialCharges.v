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
From CppL Require Import NativeKernelOpenInventory.
From CppL Require Import NativeKernelLoggedSubscript.
From CppL Require Import NativeKernelBookedEntry.
From CppL Require Import NativeKernelTicketDelta.
From CppL Require Import NativeKernelEntryHistory.
From CppL Require Import NativeKernelTableLedger.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

(* The two clocks in a scheduled miss select different service requests.
   Count only successful requests on each side. *)
Definition row_attempt step :=
  match request_at step with None => 0 | Some _ => 1 end.
Definition node_charge step :=
  match request_at step with
  | Some (_,j) => match serves_node (allocator step) j with None => 1 | _ => 0 end
  | None => 0
  end.
Definition row_charge F step :=
  match request_at step with
  | Some (m,_) => match serves_row F m with None => 1 | _ => 0 end
  | None => 0
  end.
Fixpoint total_charge (price : trial -> nat) steps :=
  match steps with
  | [] => 0
  | step :: rest => price step + total_charge price rest
  end.

Lemma total_split : forall price before after,
  total_charge price (before ++ after) = total_charge price before + total_charge price after.
Proof. intros price before. induction before as [|s rest IH];intros after;cbn [total_charge app];[lia|rewrite IH;lia]. Qed.

Theorem charge_replay : forall F steps, Forall (routed F) steps ->
  total_charge (row_charge F) steps = total_charge node_charge steps.
Proof.
  intros F steps All. induction All as [|[A [[m j]|]] rest Match All IH];[reflexivity| |].
  - cbn [total_charge row_charge node_charge allocator request_at].
    unfold routed in Match. cbn [request_at allocator] in Match. now rewrite Match,IH.
  - exact IH.
Qed.

Lemma served_charge : forall A hit event,
  served_entry A hit event ->
  node_charge (Trial A event) = (if hit then 0 else 1) /\
  row_attempt (Trial A event) = node_charge (Trial A event).
Proof.
  intros A hit [[m j]|] Served.
  - destruct Served as [-> Grant].
    cbn [node_charge request_at allocator row_attempt]. now rewrite Grant.
  - change (hit = true) in Served. subst hit. split; reflexivity.
Qed.

Lemma history_charge : forall E reserve lower heap tag f t u n R v mid tag' loc' last changes event,
  served_entry (charged_policy E reserve f t u) (has_key v R) event ->
  cell_history E reserve lower heap tag f t u n R v mid tag' loc' last changes ->
  node_charge (Trial (charged_policy E reserve f t u) event) = grant_count changes.
Proof.
  intros * Served (opened & x & start & adds & drops & -> & Open & _ & _ & End).
  rewrite count_append,(proj1 (drop_count_bound _ _ _ _ _ _ _ _ _ _ _ _ End)).
  rewrite (proj1 (served_charge _ _ _ Served)).
  unfold open_log in Open. destruct (has_key v R).
  - destruct Open as (_ & _ & _ & _ & ->). reflexivity.
  - destruct Open as (j & _ & _ & _ & _ & _ & -> & _). reflexivity.
Qed.

Theorem trail_charges : forall E lower reserve u heap tag f t steps changes full tag' loc' last,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  total_charge node_charge steps = grant_count changes.
Proof.
  intros * Trail. induction Trail as [|heap tag f t m j e Frame Fail Reason|
    heap tag f t n R v mid code loc last changes event steps actions full tag' loc' last'
      Frame Served History More IH].
  - reflexivity.
  - cbn [total_charge node_charge request_at allocator grant_count]. now rewrite Fail.
  - cbn [total_charge]. rewrite count_append,IH.
    now rewrite (history_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Served History).
Qed.

Theorem checker_serial : forall E lower reserve u heap tag f t steps changes full tag' loc' last F,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  Forall (routed F) steps ->
  serial full = serial heap + total_charge (row_charge F) steps.
Proof.
  intros * Trail Routes.
  rewrite (charge_replay _ _ Routes),(trail_charges _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail).
  exact (serial_exact _ _ _ (trail_replay _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail)).
Qed.

Theorem checker_balance : forall E lower reserve u heap tag f t steps changes full tag' loc' last F,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  Forall (routed F) steps ->
  length (cells last) + length changes = length (cells t) + 2 * total_charge (row_charge F) steps.
Proof.
  intros * Trail Routes.
  rewrite (charge_replay _ _ Routes),(trail_charges _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail).
  exact (proj2 (proj2 (trail_balance _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail))).
Qed.
