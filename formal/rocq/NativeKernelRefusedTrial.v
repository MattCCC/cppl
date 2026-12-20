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
From CppL Require Import NativeKernelTrialCharges.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

Definition no_refusal step := row_attempt step = node_charge step.

Lemma denial_distinct : forall A event hit B m j e,
  served_entry A hit event -> serves_node B j = Some e ->
  Trial A event <> Trial B (Some (m,j)).
Proof.
  intros * Served Denied Eq. injection Eq as -> ->.
  destruct Served as [_ Grant]. congruence.
Qed.

Lemma no_refusal_count : forall steps, Forall no_refusal steps ->
  total_charge row_attempt steps = total_charge node_charge steps.
Proof.
  intros steps All. induction All as [|s l Head Tail IH];[reflexivity|].
  unfold no_refusal in Head. cbn [total_charge]. now rewrite IH,Head.
Qed.

Theorem last_refusal : forall E lower reserve u heap tag f t steps changes full tag' loc' last,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  forall A m j e, In (Trial A (Some (m,j))) steps -> serves_node A j = Some e ->
    exists accepted,
      steps = accepted ++ [Trial A (Some (m,j))] /\ Forall no_refusal accepted /\
      A = charged_policy E reserve loc' last u /\
      (serves_node E j <> None \/ ~space_for E (inventory full) 1).
Proof.
  intros * Trail. induction Trail as [|heap tag f t m0 j0 e0 Frame Fail Reason|
    heap tag f t n R v mid code loc last changes event steps actions full tag' loc' last'
      Frame Served History More IH]; intros A m j e Member Denied.
  - contradiction.
  - destruct Member as [Eq|[]]. injection Eq as <- <- <-.
    exists []. split;[reflexivity|]. split;[constructor|]. exact (conj eq_refl Reason).
  - destruct Member as [Eq|Later].
    + exact (False_rect _ (denial_distinct _ _ _ _ _ _ _ Served Denied Eq)).
    + destruct (IH _ _ _ _ Later Denied) as (accepted & -> & All & Match & Reason).
      exists (Trial (charged_policy E reserve f t u) event :: accepted).
      split;[reflexivity|]. split;[|exact (conj Match Reason)].
      constructor;[exact (proj2 (served_charge _ _ _ Served))|exact All].
Qed.

Theorem refusal_cost : forall E lower reserve u heap tag f t steps changes full tag' loc' last,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  forall A m j e, In (Trial A (Some (m,j))) steps -> serves_node A j = Some e ->
    total_charge row_attempt steps = S (grant_count changes).
Proof.
  intros * Trail A m j e Member Denied.
  destruct (last_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail _ _ _ _ Member Denied)
    as (accepted & Eq & All & _).
  rewrite <- (trail_charges _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail),Eq.
  rewrite !total_split,(no_refusal_count _ All).
  cbn [total_charge row_attempt node_charge request_at allocator]. rewrite Denied. lia.
Qed.

Theorem refusal_capacity : forall E lower reserve u heap tag f t steps changes full tag' loc' last,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  forall A m j e, In (Trial A (Some (m,j))) steps -> serves_node A j = Some e ->
    serves_node E j = None ->
    ~ space_for E (inventory full) 1 /\ forall p, room_for E (inventory full) p <> true.
Proof.
  intros * Trail A m j e Member Denied Raw.
  destruct (last_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail _ _ _ _ Member Denied)
    as (accepted & _ & _ & -> & [Bad|NoSpace]);[contradiction|].
  split;[exact NoSpace|]. intros p Test.
  pose proof (trail_destination _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail) as End.
  pose proof (proj2 (two_capacity _ _ _ _ _ _ _ _ j End) (conj Raw (ex_intro _ p Test))) as Grant.
  congruence.
Qed.

Theorem request_gap : forall E lower reserve u heap tag f t steps changes full tag' loc' last,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  total_charge row_attempt steps = grant_count changes \/
    exists A m j e, In (Trial A (Some (m,j))) steps /\ serves_node A j = Some e.
Proof.
  intros * Trail. induction Trail as [|heap tag f t m j e Frame Fail Reason|
    heap tag f t n R v mid code loc last changes event steps actions full tag' loc' last'
      Frame Served History More IH].
  - left. reflexivity.
  - right. exists (charged_policy E reserve f t u),m,j,e. split;[now left|exact Fail].
  - destruct IH as [Exact|(A & m & j & e & Member & Denied)].
    + left. cbn [total_charge]. rewrite count_append,Exact,(proj2 (served_charge _ _ _ Served)).
      now rewrite (history_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Served History).
    + right. exists A,m,j,e. split;[now right|exact Denied].
Qed.

Theorem refusal_iff : forall E lower reserve u heap tag f t steps changes full tag' loc' last,
  table_log E lower reserve u heap tag f t steps changes full tag' loc' last ->
  (total_charge row_attempt steps = S (grant_count changes) <->
    exists A m j e, In (Trial A (Some (m,j))) steps /\ serves_node A j = Some e).
Proof.
  intros * Trail. split.
  - intros Gap. destruct (request_gap _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail);[lia|assumption].
  - intros (A & m & j & e & InLog & Bad).
    exact (refusal_cost _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trail _ _ _ _ InLog Bad).
Qed.
